/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import

/-!
# `OneTimePreKeyFiles::save` & `KyberPreKeyFiles::{save_one_time,save_last_resort}` (`Cli.KeygenStoresSave`)

Proves pooled `DeserHeap0` contracts for `OneTimePreKeyFiles::save` (`49` insns),
`KyberPreKeyFiles::save_one_time` (`25` insns), and `KyberPreKeyFiles::save_last_resort`
(`35` insns, hardcoded key `"1"`, `last_resort` `Dir` at `+0x28`), together with their symbol
wrappers, threading `DeserHeap0` budgets (`deserHeap0_mono`) and materializing the 40-byte `Ok(())`
padding for `ResultNeg2AnyErrOwn`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenStoresSave

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName AbiCallOk Entails Reaches
  emp ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToU128_split64
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.RecordCodecs (PreKeyRecordStructure SignedPreKeyRecordStructure)
open VerifiedLibraries.Mallocng (MallocngBlock)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustVecU8Own ResultNeg2Own ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  ProtocolKeygenContracts preKeySerPoolPhys preKeySerPoolSlots6400
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  CliKeygenPlacement CliKeygenLoadedCtx
  cliSpkEncodeToVecAtom cliOneTimePreKeyFilesSaveAtom
  cliKyberPreKeyFilesSaveOneTimeAtom cliKyberPreKeyFilesSaveLastResortAtom
  cliOneTimePreKeyFilesSaveSym cliKyberPreKeyFilesSaveOneTimeSym cliKyberPreKeyFilesSaveLastResortSym
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  KeygenPoolContracts DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  dirPutStringPoolPhys dirPutStringPoolSlots6400
  dirPutStrPoolPhys dirPutStrPoolSlots6400
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  cliSpkEncodeToVecDeserSpec
  cliOneTimePreKeyFilesSaveDeserSpec
  cliKyberPreKeyFilesSaveOneTimeDeserSpec
  cliKyberPreKeyFilesSaveLastResortDeserSpec
  opkSavePoolPhys opkSavePoolSlots6400
  kpkSaveOtPoolPhys kpkSaveOtPoolSlots6400
  kpkSaveLrPoolPhys kpkSaveLrPoolSlots6400
  spkEncodeToVecPoolPhys spkEncodeToVecPoolSlots6400
)

private theorem reaches_materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

private theorem ptsToU128_pair64 (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    ptsToU128 addr dq (hi ++ lo) = (ptsToU64 addr dq lo ∗ ptsToU64 (addr + 8#64) dq hi) := by
  rw [ptsToU128_split64]
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    ext i hi64
    rw [BitVec.getElem_extractLsb', Nat.zero_add]
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi64, ↓reduceIte]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    ext i hi64
    rw [BitVec.getElem_extractLsb']
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append,
      show ¬ (64 + i < 64) by omega, ↓reduceIte, show 64 + i - 64 = i by omega]
  rw [hlo, hhi]

private theorem pack_ok_unit_result (γ : GName) (sretPtr : BitVec 64) (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (pad : List (BitVec 8)) (hpad : pad.length = 40) :
    (ptsToU64 sretPtr .full resultOkNeg2Word ∗ ptsTo (sretPtr + 8#64) .full pad) ⊢
      ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) := by
  unfold ResultNeg2AnyErrOwn
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hsret, by decide, hpad⟩ ?_
  dsimp only
  rw [show BitVec.ofNat 64 (8 + 0) = 8#64 from rfl]
  sep_perm

private theorem growReq_le_pow30 {n : Nat} (hn : n ≤ 256) :
    48 * rawVecGrowOneCap n ≤ 2 ^ 30 := by
  unfold rawVecGrowOneCap
  simp only [Nat.max_def]
  split <;> omega

private theorem decimalBytes_one : decimalBytes 1 = [0x31#8] := by
  unfold decimalBytes; decide

private theorem poolAllocPhys_eight_eq_one : poolAllocPhys 8 = poolAllocPhys 1 := by decide

private theorem poolAllocSlots6400_eight_eq_one : poolAllocSlots6400 8 = poolAllocSlots6400 1 := by decide

/-- Pooled `OneTimePreKeyFiles::save` atom contract on `DeserHeap0` (`C09`). -/
theorem cli_opk_save_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (proto : ProtocolKeygenContracts onExit pl ctx γ)
    (sretPtr dirPtr pathPtr recPtr : BitVec 64) (pathLen : Nat) (dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (id recId : BitVec 32) (pubBytes privBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliOneTimePreKeyFilesSaveAtom.id) ctx
      (cliOneTimePreKeyFilesSaveDeserSpec γ pl sretPtr dirPtr pathPtr recPtr pathLen dqRec
        changed id recId pubBytes privBytes gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let _ := hplR; let _ := hrt
  have hcode : ctx ⊢ CodeAtomLoaded cliOneTimePreKeyFilesSaveAtom pl :=
    hctxK.trans (by unfold CliKeygenLoadedCtx; sep_cancel)
  have hven28 := hplK.no_veneers cliOneTimePreKeyFilesSaveAtom.id 0x28
  have hven34 := hplK.no_veneers cliOneTimePreKeyFilesSaveAtom.id 0x34
  have hven60 := hplK.no_veneers cliOneTimePreKeyFilesSaveAtom.id 0x60
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [cliOneTimePreKeyFilesSaveDeserSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hsret, hch, hlen30, hphys, hslots⟩
  subst hx0 hx1 hx3
  sym_stack_alloc 160
  sym_steps
  have hspF_bnd : (rb.sp - 160#64).toNat + 160 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by bv_omega)]
    have := rb.sp.isLt; change _ - 160 + 160 ≤ _; omega
  have hdec_bnd : (rb.sp - 160#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 160#64).toNat + 8 < _; omega)]
    change (rb.sp - 160#64).toNat + 8 + 24 ≤ _; omega
  have hdec_pre : (rb.sp - 160#64 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
      DECIMAL_POOL_PHYS ≤ remPhys ∧ DECIMAL_POOL_SLOTS6400 ≤ remSlots6400 := by
    unfold opkSavePoolPhys at hphys
    unfold opkSavePoolSlots6400 at hslots
    exact ⟨hdec_bnd, by omega, by omega⟩
  have hid_eq : (BitVec.zeroExtend 64 (rb.x2.truncate 32)).truncate 32 = id := by
    simpa using hx2
  sym_call (pool.decimal_ok (rb.sp - 160#64 + 8#64) id gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  sym_steps
  let p1 := remPhys - DECIMAL_POOL_PHYS
  let s1 := remSlots6400 - DECIMAL_POOL_SLOTS6400
  have hser_bnd : (rb.sp - 160#64 + 64#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 160#64).toNat + 64 < _; omega)]
    change (rb.sp - 160#64).toNat + 64 + 48 ≤ _; omega
  have hser_pre : (rb.sp - 160#64 + 64#64).toNat + 48 ≤ 2 ^ 64 ∧
      pubBytes.length + privBytes.length + 32 ≤ 2 ^ 30 ∧
      preKeySerPoolPhys pubBytes.length privBytes.length ≤ p1 ∧
      preKeySerPoolSlots6400 pubBytes.length privBytes.length ≤ s1 := by
    dsimp only [p1, s1]
    unfold opkSavePoolPhys at hphys
    unfold opkSavePoolSlots6400 at hslots
    unfold preKeySerPoolPhys preKeySerPoolSlots6400
    exact ⟨hser_bnd, hlen30, by omega, by omega⟩
  rw [show rb.sp - 160#64 + 112#64 - 48#64 = rb.sp - 160#64 + 64#64 by bv_omega]
  sym_call (proto.pre_key_record_serialize_ok (rb.sp - 160#64 + 64#64) rb.x3 dqRec
    pubBytes privBytes recId gid0 ma0 m0 paFloor saFloor p1 s1)
  let ser := PreKeyRecordStructure.encode ⟨recId, pubBytes, privBytes⟩
  dsimp only [ResultNeg2Own]
  sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show rb.sp - 160#64 + 64#64 + 8#64 = rb.sp - 160#64 + 72#64 by bv_omega,
      show rb.sp - 160#64 + 64#64 + BitVec.ofNat 64 (8 + 24) = rb.sp - 160#64 + 96#64 by bv_omega]
  refine Reaches.mono_pre (by
    have hv : RustVecU8Own (MallocngBlock γ) (rb.sp - 160#64 + 72#64) .full ser ⊢
        ∃ₛ capS bufS,
          ⌜(rb.sp - 160#64 + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ ser.length ≤ capS ∧
            capS < 2 ^ 63 ∧ bufS ≠ 0#64 ∧ bufS.toNat + capS ≤ 2 ^ 64⌝ ∗
          ptsToU128 (rb.sp - 160#64 + 72#64) .full (bufS ++ BitVec.ofNat 64 capS) ∗
          ptsToU64 (rb.sp - 160#64 + 88#64) .full (BitVec.ofNat 64 ser.length) ∗
          (if capS = 0 then emp else ptsTo bufS .full ser ∗
            (ptsToUninit (bufS + BitVec.ofNat 64 ser.length) (capS - ser.length) ∗
              MallocngBlock γ bufS capS)) := by
      unfold RustVecU8Own; simp only [↓reduceIte]
      apply sepExists_elim; intro c; apply sepExists_elim; intro b
      apply pure_sepConj_elim_left; intro hp
      apply Entails.trans _ (sepExists_intro _ c)
      apply Entails.trans _ (sepExists_intro _ b)
      rw [ptsToU128_pair64,
        show (rb.sp - 160#64 + 72#64) + 8#64 = rb.sp - 160#64 + 80#64 by bv_omega,
        show (rb.sp - 160#64 + 72#64) + 16#64 = rb.sp - 160#64 + 88#64 by bv_omega]
      exact pure_sepConj_intro_left hp (by sep_perm)
    sep_rw [hv]; exact Entails.rfl) ?_
  sym_open_inv as ⟨capS, bufS, _, hleS, h63S, hneS, hbufS⟩
  sym_steps
  refine Reaches.mono_pre (by
    have hv2 : (ptsToU128 (rb.sp - 160#64 + 32#64) .full (bufS ++ BitVec.ofNat 64 capS) ∗
        ptsToU64 (rb.sp - 160#64 + 48#64) .full (BitVec.ofNat 64 ser.length) ∗
        (if capS = 0 then emp else ptsTo bufS .full ser ∗
          (ptsToUninit (bufS + BitVec.ofNat 64 ser.length) (capS - ser.length) ∗
            MallocngBlock γ bufS capS))) ⊢
        RustVecU8Own (MallocngBlock γ) (rb.sp - 160#64 + 32#64) .full ser := by
      unfold RustVecU8Own; simp only [↓reduceIte]
      apply Entails.trans _ (sepExists_intro _ capS)
      apply Entails.trans _ (sepExists_intro _ bufS)
      have hb32 : (rb.sp - 160#64 + 32#64).toNat + 24 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 160#64).toNat + 32 < _; omega)]
        change (rb.sp - 160#64).toNat + 32 + 24 ≤ _; omega
      rw [ptsToU128_pair64,
        show (rb.sp - 160#64 + 32#64) + 8#64 = rb.sp - 160#64 + 40#64 by bv_omega,
        show (rb.sp - 160#64 + 32#64) + 16#64 = rb.sp - 160#64 + 48#64 by bv_omega]
      exact pure_sepConj_intro_left ⟨hb32, hleS, h63S, hneS, hbufS⟩ (by sep_perm)
    sep_rw [hv2]; exact Entails.rfl) ?_
  let p2 := p1 - preKeySerPoolPhys pubBytes.length privBytes.length
  let s2 := s1 - preKeySerPoolSlots6400 pubBytes.length privBytes.length
  have hput_pre : 48 * rawVecGrowOneCap changed.length ≤ 2 ^ 30 ∧
      dirPutStringPoolPhys changed.length ≤ p2 ∧
      dirPutStringPoolSlots6400 changed.length ≤ s2 := by
    dsimp only [p2, s2, p1, s1]
    unfold opkSavePoolPhys at hphys
    unfold opkSavePoolSlots6400 at hslots
    unfold preKeySerPoolPhys preKeySerPoolSlots6400
    exact ⟨growReq_le_pow30 hch, by omega, by omega⟩
  sym_call (pool.dir_put_string_ok rb.x1 pathPtr (rb.sp - 160#64 + 8#64) (rb.sp - 160#64 + 32#64)
    pathLen changed (decimalBytes id.toNat) ser gid0 ma0 m0 paFloor saFloor p2 s2)
  rw [show (48 : Nat) = 8 + 40 from rfl, ptsToUninit_add (by decide)]
  sym_steps
  refine reaches_materialize_uninit (rb.x0 + 8#64) 40 (by sep_frame; exact Entails.rfl) fun pad hpad => ?_
  sym_stack_free
  refine Reaches.mono_pre (by
    have hres := pack_ok_unit_result γ rb.x0 hsret pad hpad
    have hheap := deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
      (paFloor := paFloor) (saFloor := saFloor)
      (remPhys := p2 - dirPutStringPoolPhys changed.length)
      (remPhys' := remPhys - opkSavePoolPhys pubBytes.length privBytes.length changed.length)
      (remSlots6400 := s2 - dirPutStringPoolSlots6400 changed.length)
      (remSlots6400' := remSlots6400 - opkSavePoolSlots6400 pubBytes.length privBytes.length changed.length)
      (by dsimp only [p2, p1]; unfold opkSavePoolPhys preKeySerPoolPhys; omega)
      (by dsimp only [s2, s1]; unfold opkSavePoolSlots6400 preKeySerPoolSlots6400; omega)
    sep_rw [hres]; sep_rw [hheap]; exact Entails.rfl) ?_
  sym_ret

/-- Symbol-addressed `OneTimePreKeyFiles::save` contract (`0-sorry` wrapper). -/
theorem cli_opk_save_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (proto : ProtocolKeygenContracts onExit pl ctx γ)
    (sretPtr dirPtr pathPtr recPtr : BitVec 64) (pathLen : Nat) (dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (id recId : BitVec 32) (pubBytes privBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr cliOneTimePreKeyFilesSaveSym) ctx
      (cliOneTimePreKeyFilesSaveDeserSpec γ pl sretPtr dirPtr pathPtr recPtr pathLen dqRec
        changed id recId pubBytes privBytes gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_opk_save]
  exact cli_opk_save_deser_atom_ok hplR hplK hctxK hrt pool proto sretPtr dirPtr pathPtr recPtr
    pathLen dqRec changed id recId pubBytes privBytes gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Pooled `KyberPreKeyFiles::save_one_time` atom contract on `DeserHeap0` (`C09`). -/
theorem cli_kpk_save_one_time_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hspkEnc : ∀ sretPtr recPtr dqRec rec gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliSpkEncodeToVecAtom.id) ctx
        (cliSpkEncodeToVecDeserSpec γ pl sretPtr recPtr dqRec rec gid0 ma0 m0 paF saF rp rs))
    (sretPtr kyberFilesPtr pathPtr recPtr : BitVec 64) (pathLen : Nat) (dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (id : BitVec 32) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliKyberPreKeyFilesSaveOneTimeAtom.id) ctx
      (cliKyberPreKeyFilesSaveOneTimeDeserSpec γ pl sretPtr kyberFilesPtr pathPtr recPtr pathLen
        dqRec changed id rec gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let _ := hplR; let _ := hrt
  have hcode : ctx ⊢ CodeAtomLoaded cliKyberPreKeyFilesSaveOneTimeAtom pl :=
    hctxK.trans (by unfold CliKeygenLoadedCtx; sep_cancel)
  have hven28 := hplK.no_veneers cliKyberPreKeyFilesSaveOneTimeAtom.id 0x28
  have hven34 := hplK.no_veneers cliKyberPreKeyFilesSaveOneTimeAtom.id 0x34
  have hven44 := hplK.no_veneers cliKyberPreKeyFilesSaveOneTimeAtom.id 0x44
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [cliKyberPreKeyFilesSaveOneTimeDeserSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hsret, hch, hlen30, hphys, hslots⟩
  subst hx0 hx1 hx3
  sym_stack_alloc 96
  sym_steps
  have hspF_bnd : (rb.sp - 96#64).toNat + 96 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by bv_omega)]
    have := rb.sp.isLt; change _ - 96 + 96 ≤ _; omega
  have hdec_pre : (rb.sp - 96#64).toNat + 24 ≤ 2 ^ 64 ∧
      DECIMAL_POOL_PHYS ≤ remPhys ∧ DECIMAL_POOL_SLOTS6400 ≤ remSlots6400 := by
    unfold kpkSaveOtPoolPhys at hphys
    unfold kpkSaveOtPoolSlots6400 at hslots
    exact ⟨by omega, by omega, by omega⟩
  have hid_eq : (BitVec.zeroExtend 64 (rb.x2.truncate 32)).truncate 32 = id := by
    simpa using hx2
  sym_call (pool.decimal_ok (rb.sp - 96#64) id gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  sym_steps
  let p1 := remPhys - DECIMAL_POOL_PHYS
  let s1 := remSlots6400 - DECIMAL_POOL_SLOTS6400
  have henc_bnd : (rb.sp - 96#64 + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 96#64).toNat + 24 < _; omega)]
    change (rb.sp - 96#64).toNat + 24 + 24 ≤ _; omega
  have henc_pre : (rb.sp - 96#64 + 24#64).toNat + 24 ≤ 2 ^ 64 ∧
      (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 30 ∧
      spkEncodeToVecPoolPhys rec ≤ p1 ∧ spkEncodeToVecPoolSlots6400 rec ≤ s1 := by
    dsimp only [p1, s1]
    unfold kpkSaveOtPoolPhys at hphys
    unfold kpkSaveOtPoolSlots6400 at hslots
    exact ⟨henc_bnd, hlen30, by omega, by omega⟩
  sym_call (hspkEnc (rb.sp - 96#64 + 24#64) rb.x3 dqRec rec gid0 ma0 m0 paFloor saFloor p1 s1)
  sym_steps
  let p2 := p1 - spkEncodeToVecPoolPhys rec
  let s2 := s1 - spkEncodeToVecPoolSlots6400 rec
  have hput_pre : 48 * rawVecGrowOneCap changed.length ≤ 2 ^ 30 ∧
      dirPutStringPoolPhys changed.length ≤ p2 ∧
      dirPutStringPoolSlots6400 changed.length ≤ s2 := by
    dsimp only [p2, s2, p1, s1]
    unfold kpkSaveOtPoolPhys at hphys
    unfold kpkSaveOtPoolSlots6400 at hslots
    exact ⟨growReq_le_pow30 hch, by omega, by omega⟩
  sym_call (pool.dir_put_string_ok rb.x1 pathPtr (rb.sp - 96#64) (rb.sp - 96#64 + 24#64)
    pathLen changed (decimalBytes id.toNat) (SignedPreKeyRecordStructure.encode rec)
    gid0 ma0 m0 paFloor saFloor p2 s2)
  rw [show (48 : Nat) = 8 + 40 from rfl, ptsToUninit_add (by decide)]
  sym_steps
  refine reaches_materialize_uninit (rb.x0 + 8#64) 40 (by sep_frame; exact Entails.rfl) fun pad hpad => ?_
  sym_stack_free
  refine Reaches.mono_pre (by
    have hres := pack_ok_unit_result γ rb.x0 hsret pad hpad
    have hheap := deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
      (paFloor := paFloor) (saFloor := saFloor)
      (remPhys := p2 - dirPutStringPoolPhys changed.length)
      (remPhys' := remPhys - kpkSaveOtPoolPhys rec changed.length)
      (remSlots6400 := s2 - dirPutStringPoolSlots6400 changed.length)
      (remSlots6400' := remSlots6400 - kpkSaveOtPoolSlots6400 rec changed.length)
      (by dsimp only [p2, p1]; unfold kpkSaveOtPoolPhys; omega)
      (by dsimp only [s2, s1]; unfold kpkSaveOtPoolSlots6400; omega)
    sep_rw [hres]; sep_rw [hheap]; exact Entails.rfl) ?_
  sym_ret

/-- Symbol-addressed `KyberPreKeyFiles::save_one_time` contract (`0-sorry` wrapper). -/
theorem cli_kpk_save_one_time_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hspkEnc : ∀ sretPtr recPtr dqRec rec gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliSpkEncodeToVecAtom.id) ctx
        (cliSpkEncodeToVecDeserSpec γ pl sretPtr recPtr dqRec rec gid0 ma0 m0 paF saF rp rs))
    (sretPtr kyberFilesPtr pathPtr recPtr : BitVec 64) (pathLen : Nat) (dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (id : BitVec 32) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr cliKyberPreKeyFilesSaveOneTimeSym) ctx
      (cliKyberPreKeyFilesSaveOneTimeDeserSpec γ pl sretPtr kyberFilesPtr pathPtr recPtr pathLen
        dqRec changed id rec gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_kpk_save_one_time]
  exact cli_kpk_save_one_time_deser_atom_ok hplR hplK hctxK hrt pool hspkEnc sretPtr kyberFilesPtr
    pathPtr recPtr pathLen dqRec changed id rec gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Pooled `KyberPreKeyFiles::save_last_resort` atom contract on `DeserHeap0` (`C09`). -/
theorem cli_kpk_save_last_resort_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hspkEnc : ∀ sretPtr recPtr dqRec rec gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliSpkEncodeToVecAtom.id) ctx
        (cliSpkEncodeToVecDeserSpec γ pl sretPtr recPtr dqRec rec gid0 ma0 m0 paF saF rp rs))
    (sretPtr kyberFilesPtr pathPtr recPtr : BitVec 64) (pathLen : Nat) (dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliKyberPreKeyFilesSaveLastResortAtom.id) ctx
      (cliKyberPreKeyFilesSaveLastResortDeserSpec γ pl sretPtr kyberFilesPtr pathPtr recPtr pathLen
        dqRec changed rec gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let _ := hplR; let _ := hrt
  have hcode : ctx ⊢ CodeAtomLoaded cliKyberPreKeyFilesSaveLastResortAtom pl :=
    hctxK.trans (by unfold CliKeygenLoadedCtx; sep_cancel)
  have hven40 := hplK.no_veneers cliKyberPreKeyFilesSaveLastResortAtom.id 0x40
  have hven5c := hplK.no_veneers cliKyberPreKeyFilesSaveLastResortAtom.id 0x5c
  have hven6c := hplK.no_veneers cliKyberPreKeyFilesSaveLastResortAtom.id 0x6c
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [cliKyberPreKeyFilesSaveLastResortDeserSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hsret, hkf80, hch, hlen30, hphys, hslots⟩
  subst hx0 hx1 hx2
  sym_stack_alloc 96
  sym_steps
  have hspF_bnd : (rb.sp - 96#64).toNat + 96 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by bv_omega)]
    have := rb.sp.isLt; change _ - 96 + 96 ≤ _; omega
  have hkey_bnd : (rb.sp - 96#64 + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 96#64).toNat + 24 < _; omega)]
    change (rb.sp - 96#64).toNat + 24 + 24 ≤ _; omega
  have hres_phys : poolAllocPhys (Nat.max 8 1) ≤ remPhys := by
    unfold kpkSaveLrPoolPhys dirPutStrPoolPhys at hphys
    rw [show Nat.max 8 1 = 8 from rfl, poolAllocPhys_eight_eq_one]; omega
  have hres_slots : poolAllocSlots6400 (Nat.max 8 1) ≤ remSlots6400 := by
    unfold kpkSaveLrPoolSlots6400 dirPutStrPoolSlots6400 at hslots
    rw [show Nat.max 8 1 = 8 from rfl, poolAllocSlots6400_eight_eq_one]; omega
  have hres_pre : (rb.sp - 96#64 + 24#64).toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ 0 + 1 ∧
      Nat.max 8 1 ≤ 2 ^ 30 := ⟨by omega, by omega, by decide⟩
  sym_call (pool.do_reserve_fresh_u8_ok (rb.sp - 96#64 + 24#64) 1#64
    gid0 ma0 m0 paFloor saFloor 0 1 remPhys remSlots6400)
  sym_open_inv as ⟨keyBuf, hkb_ne, hkb_al, hkb_va, hkb_bnd⟩
  simp only [show Nat.max 8 1 = 8 from rfl] at hkb_va hkb_bnd ⊢
  have hsplit8 : ptsToUninit keyBuf 8 = (ptsToUninit keyBuf 1 ∗ ptsToUninit (keyBuf + 1#64) 7) := by
    rw [show (8 : Nat) = 1 + 7 from rfl, ptsToUninit_add (by decide)]
  rw [hsplit8]
  sym_steps
  refine Reaches.mono_pre (by
    have hkeyVec : (ptsToU64 (rb.sp - 96#64 + 24#64) .full (BitVec.ofNat 64 8) ∗
        ptsToU64 (rb.sp - 96#64 + 32#64) .full keyBuf ∗
        ptsToU64 (rb.sp - 96#64 + 40#64) .full 1#64 ∗
        ptsTo keyBuf .full [0x31#8] ∗
        ptsToUninit (keyBuf + 1#64) 7 ∗ MallocngBlock γ keyBuf 8) ⊢
        RustVecU8Own (MallocngBlock γ) (rb.sp - 96#64 + 24#64) .full (decimalBytes 1) := by
      rw [decimalBytes_one]
      unfold RustVecU8Own; simp only [↓reduceIte]
      apply Entails.trans _ (sepExists_intro _ 8)
      apply Entails.trans _ (sepExists_intro _ keyBuf)
      rw [show (rb.sp - 96#64 + 24#64) + 8#64 = rb.sp - 96#64 + 32#64 by bv_omega,
        show (rb.sp - 96#64 + 24#64) + 16#64 = rb.sp - 96#64 + 40#64 by bv_omega]
      refine pure_sepConj_intro_left ⟨hkey_bnd, by decide, by decide, hkb_ne, hkb_bnd⟩ ?_
      simp only [show (8 : Nat) ≠ 0 by decide, ↓reduceIte, List.length_singleton,
        show (8 : Nat) - 1 = 7 from rfl]
      sep_perm
    sep_rw [hkeyVec]; exact Entails.rfl) ?_
  let p1 := remPhys - poolAllocPhys 8
  let s1 := remSlots6400 - poolAllocSlots6400 8
  have henc_pre : (rb.sp - 96#64).toNat + 24 ≤ 2 ^ 64 ∧
      (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 30 ∧
      spkEncodeToVecPoolPhys rec ≤ p1 ∧ spkEncodeToVecPoolSlots6400 rec ≤ s1 := by
    dsimp only [p1, s1]
    unfold kpkSaveLrPoolPhys dirPutStrPoolPhys at hphys
    unfold kpkSaveLrPoolSlots6400 dirPutStrPoolSlots6400 at hslots
    rw [poolAllocPhys_eight_eq_one, poolAllocSlots6400_eight_eq_one]
    exact ⟨by omega, hlen30, by omega, by omega⟩
  sym_call (hspkEnc (rb.sp - 96#64) rb.x2 dqRec rec gid0 ma0 m0 paFloor saFloor p1 s1)
  sym_steps
  let p2 := p1 - spkEncodeToVecPoolPhys rec
  let s2 := s1 - spkEncodeToVecPoolSlots6400 rec
  have hput_pre : 48 * rawVecGrowOneCap changed.length ≤ 2 ^ 30 ∧
      dirPutStringPoolPhys changed.length ≤ p2 ∧
      dirPutStringPoolSlots6400 changed.length ≤ s2 := by
    dsimp only [p2, s2, p1, s1]
    unfold kpkSaveLrPoolPhys dirPutStrPoolPhys at hphys
    unfold kpkSaveLrPoolSlots6400 dirPutStrPoolSlots6400 at hslots
    rw [poolAllocPhys_eight_eq_one, poolAllocSlots6400_eight_eq_one]
    exact ⟨growReq_le_pow30 hch, by omega, by omega⟩
  sym_call (pool.dir_put_string_ok (rb.x1 + 40#64) pathPtr (rb.sp - 96#64 + 24#64) (rb.sp - 96#64)
    pathLen changed (decimalBytes 1) (SignedPreKeyRecordStructure.encode rec)
    gid0 ma0 m0 paFloor saFloor p2 s2)
  rw [show (48 : Nat) = 8 + 40 from rfl, ptsToUninit_add (by decide)]
  sym_steps
  refine reaches_materialize_uninit (rb.x0 + 8#64) 40 (by sep_frame; exact Entails.rfl) fun pad hpad => ?_
  sym_stack_free
  refine Reaches.mono_pre (by
    have hres := pack_ok_unit_result γ rb.x0 hsret pad hpad
    have hheap := deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
      (paFloor := paFloor) (saFloor := saFloor)
      (remPhys := p2 - dirPutStringPoolPhys changed.length)
      (remPhys' := remPhys - kpkSaveLrPoolPhys rec changed.length)
      (remSlots6400 := s2 - dirPutStringPoolSlots6400 changed.length)
      (remSlots6400' := remSlots6400 - kpkSaveLrPoolSlots6400 rec changed.length)
      (by dsimp only [p2, p1]; unfold kpkSaveLrPoolPhys dirPutStrPoolPhys; rw [poolAllocPhys_eight_eq_one]; omega)
      (by dsimp only [s2, s1]; unfold kpkSaveLrPoolSlots6400 dirPutStrPoolSlots6400; rw [poolAllocSlots6400_eight_eq_one]; omega)
    sep_rw [hres]; sep_rw [hheap]; exact Entails.rfl) ?_
  sym_ret

/-- Symbol-addressed `KyberPreKeyFiles::save_last_resort` contract (`0-sorry` wrapper). -/
theorem cli_kpk_save_last_resort_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hspkEnc : ∀ sretPtr recPtr dqRec rec gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliSpkEncodeToVecAtom.id) ctx
        (cliSpkEncodeToVecDeserSpec γ pl sretPtr recPtr dqRec rec gid0 ma0 m0 paF saF rp rs))
    (sretPtr kyberFilesPtr pathPtr recPtr : BitVec 64) (pathLen : Nat) (dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr cliKyberPreKeyFilesSaveLastResortSym) ctx
      (cliKyberPreKeyFilesSaveLastResortDeserSpec γ pl sretPtr kyberFilesPtr pathPtr recPtr pathLen
        dqRec changed rec gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_kpk_save_last_resort]
  exact cli_kpk_save_last_resort_deser_atom_ok hplR hplK hctxK hrt pool hspkEnc sretPtr
    kyberFilesPtr pathPtr recPtr pathLen dqRec changed rec gid0 ma0 m0 paFloor saFloor
    remPhys remSlots6400

end LibsignalBinary.Proofs.Cli.KeygenStoresSave
