/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5SliceConcatDecomp
import GeneratedLean.VDec.CliV5KeygenPubKyberDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseConcat2

/-!
# `PublicFiles::kyber_pre_key` Pooled Proof & `CliKeygenAtomContracts` Assembly (`Cli.KeygenPublicKyber`)

Proves `slice_concat3_nz_deser_gen_ok` and `cli_pub_kyber_pre_key_deser_atom_ok` (`140` insns) via
ProofLib V5 (`CliV5SliceConcatDecomp`, `CliV5KeygenPubKyberDecomp`) over full-range `.gib2`
`DeserHeap0`, plus `0-sorry` assembly `cli_keygen_atom_contracts_of_parts` (`C11`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenPublicKyber

open Arm64 (leBytes32 leBytes64 leBytes128 USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails GName AbiSpec AbiCallOk
  CodeAtomLoaded emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noVeneers)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.SignalSession (le32)
open ProofLib.V4 (Val)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch)
open ProofLib.Core.V5 (MidProg wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ProgLinked
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ProgLinked_empty
  abiCallOk_of_wpProgCall_gpr abiCallOk_of_wpProgCall_sret_first
  matchGprList
)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rustDeallocSym)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustVecU8Own ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes SignedPreKeyRecordStructureOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  kemPublicKeyLengthSym kemPublicKeyLengthSpec
  decimalBytes_le_nine decimalBytes_gt_nine
  decimalBytes_length_pos decimalBytes_u32_length_le_ten
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (
  cliSliceConcatAtom cliExactByteVecOwn_to_vec
  ofNat64_ne_zero ofNat64_add ofNat64_sub
  pack_exact_sret ptsTo_opt_merge
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresLoadedCtx CliStoresCodeCtxPart1)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (prostEncodeVarintCapSpec)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  CliKeygenPlacement CliKeygenLoadedCtx
  cliEncodeVarintAtom cliSpkEncodeToVecAtom cliKyberPreKeyNewAtom
  cliOneTimePreKeyFilesSaveAtom cliKyberPreKeyFilesSaveOneTimeAtom
  cliKyberPreKeyFilesSaveLastResortAtom
  cliPublicFilesOneTimePreKeyAtom cliPublicFilesKyberPreKeyAtom
  cliPublicFilesKyberPreKeySym
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  pathPoolPhys pathPoolSlots6400 dirPutStringPoolPhys dirPutStringPoolSlots6400
  KeygenPoolContracts
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  pubKyberPoolPhys pubKyberPoolSlots6400
  cliSpkEncodeToVecDeserSpec cliKyberPreKeyNewDeserSpec
  cliOneTimePreKeyFilesSaveDeserSpec cliKyberPreKeyFilesSaveOneTimeDeserSpec
  cliKyberPreKeyFilesSaveLastResortDeserSpec cliPublicFilesOneTimePreKeyDeserSpec
  cliPublicFilesKyberPreKeyDeserSpec CliKeygenAtomContracts
)
open GeneratedLean.VDec.CliV5SliceConcatDecomp (
  cliSliceConcat_cc cliSliceConcat_ccTable cliSliceConcat_hints
  cliSliceConcat_l2 cliSliceConcat_lowerSoundWith
)
open GeneratedLean.VDec.CliV5KeygenPubKyberDecomp (
  cliKeygenPubKyber_cc cliKeygenPubKyber_ccTable cliKeygenPubKyber_hints
  cliKeygenPubKyber_l2 cliKeygenPubKyber_lowerSoundWith
)

/-! ## 1. Pure & Framing Helpers -/

private theorem pull_vec_exists {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {R Q : SepProp}
    (h : ∀ cap bufPtr,
      ptr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      (ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) dq bufPtr ∗
        ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr dq bs ∗
           (if dq = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
            else emp)) ∗ R) ⊢ Q) :
    (RustVecU8Own block ptr dq bs ∗ R) ⊢ Q := by
  dsimp only [RustVecU8Own]
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun bufPtr => ?_
  rw [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨h24, hle, h63, hne, hbnd⟩ => ?_
  exact Entails.trans (by sep_perm) (h cap bufPtr h24 hle h63 hne hbnd)

private theorem open_spk_pub_sig {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {dq : Dfrac} {rec : SignedPreKeyRecordStructure} :
    SignedPreKeyRecordStructureOwn block ptr dq rec ⊢
      ∃ₛ pad4 : List (BitVec 8), ∃ₛ pkCap : Nat, ∃ₛ pkPtr : BitVec 64,
        ∃ₛ sigCap : Nat, ∃ₛ sigPtr : BitVec 64,
        ⌜ptr.toNat + 88 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧
          ptr.toNat + 24 ≤ 2 ^ 64 ∧ rec.publicKey.length ≤ pkCap ∧ pkCap < 2 ^ 63 ∧
          pkPtr ≠ 0#64 ∧ pkPtr.toNat + pkCap ≤ 2 ^ 64 ∧
          (ptr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ rec.signature.length ≤ sigCap ∧ sigCap < 2 ^ 63 ∧
          sigPtr ≠ 0#64 ∧ sigPtr.toNat + sigCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr dq (BitVec.ofNat 64 pkCap) ∗
        ptsToU64 (ptr + 8#64) dq pkPtr ∗
        ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 rec.publicKey.length) ∗
        (if pkCap = 0 then emp
         else ptsTo pkPtr dq rec.publicKey ∗
           (if dq = .full then
              ptsToUninit (pkPtr + BitVec.ofNat 64 rec.publicKey.length) (pkCap - rec.publicKey.length) ∗
              block pkPtr pkCap
            else emp)) ∗
        RustVecU8Own block (ptr + 24#64) dq rec.privateKey ∗
        ptsToU64 (ptr + 48#64) dq (BitVec.ofNat 64 sigCap) ∗
        ptsToU64 (ptr + 56#64) dq sigPtr ∗
        ptsToU64 (ptr + 64#64) dq (BitVec.ofNat 64 rec.signature.length) ∗
        (if sigCap = 0 then emp
         else ptsTo sigPtr dq rec.signature ∗
           (if dq = .full then
              ptsToUninit (sigPtr + BitVec.ofNat 64 rec.signature.length) (sigCap - rec.signature.length) ∗
              block sigPtr sigCap
            else emp)) ∗
        ptsToU64 (ptr + 72#64) dq rec.timestamp ∗
        ptsToU32 (ptr + 80#64) dq rec.id ∗
        ptsTo (ptr + 84#64) dq pad4 := by
  dsimp only [SignedPreKeyRecordStructureOwn]
  refine sepExists_elim fun pad4 => pure_sepConj_elim_left fun ⟨h88, hp4⟩ => ?_
  refine pull_vec_exists fun pkCap pkPtr hpk24 hpk_le hpk63 hpk_ne hpk_bnd => ?_
  refine Entails.trans (by sep_cancel; exact Entails.rfl)
    (pull_vec_exists (ptr := ptr + 48#64) (bs := rec.signature)
      fun sigCap sigPtr hsig24 hsig_le hsig63 hsig_ne hsig_bnd => ?_)
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine Entails.trans ?_ (sepExists_intro _ pkCap)
  refine Entails.trans ?_ (sepExists_intro _ pkPtr)
  refine Entails.trans ?_ (sepExists_intro _ sigCap)
  refine Entails.trans ?_ (sepExists_intro _ sigPtr)
  refine pure_sepConj_intro_left
    ⟨h88, hp4, hpk24, hpk_le, hpk63, hpk_ne, hpk_bnd, hsig24, hsig_le, hsig63, hsig_ne, hsig_bnd⟩ ?_
  simp only [BitVec.add_assoc]
  sep_perm

private theorem forget_ptsTo_goal
    {P : ProofLib.Core.V5.MidProg} {ext : Arm64EnvCtx}
    {cfg : arm64V4Arch.CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {sym cc : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {Pre R : SepProp} {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) (hperm : Pre ⊢ ptsTo addr .full bs ∗ R)
    (hCont : (ptsToUninit addr n ∗ R) ⊢ ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    Pre ⊢ ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine Entails.trans hperm ?_
  refine Entails.trans (AtomSep.sepConj_mono (by
    have h := AtomSep.IPM.ptsTo_to_uninit (L := AtomSep.IPM.instIpmLogicAtomSep) addr bs
    rw [hlen] at h; exact h) Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  refine Entails.trans (AtomSep.bupd_mono hCont) ?_
  exact (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall P ext cfg ab (fun o _ => onExit o)
    sym cc argVars rest env k).elim_bupd

private theorem pull_pure_mid {P R Q : SepProp} {φ : Prop}
    (hperm : P ⊢ ⌜φ⌝ ∗ R) (h : φ → R ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (pure_sepConj_elim_left h)

private theorem forget_u64_goal
    {P : ProofLib.Core.V5.MidProg} {ext : Arm64EnvCtx}
    {cfg : arm64V4Arch.CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {sym cc : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {Pre R : SepProp} {addr v : BitVec 64}
    (hperm : Pre ⊢ ptsToU64 addr .full v ∗ R)
    (hCont : (ptsToUninit addr 8 ∗ R) ⊢ ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    Pre ⊢ ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  forget_ptsTo_goal (addr := addr) (bs := leBytes64 v) (n := 8)
    (by simp [leBytes64, AsmCore.leBytes64]) hperm hCont

private theorem mat_uninit_goal {P R Q : SepProp} [hE : AtomSep.IPM.ElimUninit Q]
    (addr : BitVec 64) (len : Nat) (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hCont : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ R) ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (hE.elim_uninit addr len R hCont)

private theorem ptsToU64_pair_to_u128 (p lo hi : BitVec 64) :
    (ptsToU64 p .full lo ∗ ptsToU64 (p + 8#64) .full hi) =
      AtomSep.ptsToU128 p .full (hi ++ lo) := by
  change (ptsTo p .full (Arm64.leBytes64 lo) ∗ ptsTo (p + 8#64) .full (Arm64.leBytes64 hi)) =
    ptsTo p .full (Arm64.leBytes128 (hi ++ lo))
  rw [ProofLib.Core.V5.leBytes128_append64, AtomSep.ptsTo_append (by simp)]
  rfl

private theorem sliceConcat3_sign_zero {tot : Nat} (htot63 : tot < 2 ^ 63) :
    (BitVec.ofNat 64 tot &&& 0x8000000000000000#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tot < 2 ^ 64)]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and]
  rw [show (9223372036854775808 % 2 ^ 64 : Nat) = 2 ^ 63 by decide +kernel,
      show (0 % 2 ^ 64 : Nat) = 0 by decide +kernel, Nat.zero_testBit, Nat.testBit_two_pow]
  by_cases hk : k = 63
  · subst hk
    rw [show tot.testBit 63 = false by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt htot63]; decide +kernel]
    rfl
  · simp [Ne.symm hk]

private theorem decimalBytes_eq_parse (n : Nat) :
    decimalBytes n = LibsignalBinary.Proofs.Cli.ParseDefs.decimalBytes n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    unfold decimalBytes
    by_cases h9 : m ≤ 9
    · rw [decimalBytes_le_nine h9]; simp [h9]
    · rw [decimalBytes_gt_nine (by omega)]; simp [h9, ih (m / 10) (by omega)]

private theorem poolAllocPhys_mono {a b : Nat} (h : a ≤ b) :
    poolAllocPhys a ≤ poolAllocPhys b := by
  unfold poolAllocPhys
  repeat (first | split | omega)

private theorem poolAllocSlots6400_mono {a b : Nat} (h : a ≤ b) :
    poolAllocSlots6400 a ≤ poolAllocSlots6400 b := by
  unfold poolAllocSlots6400
  repeat (first | split | omega)

private theorem pathPoolPhys_mono_name {dirLen a b : Nat} (h : a ≤ b) :
    pathPoolPhys dirLen a ≤ pathPoolPhys dirLen b := by
  unfold pathPoolPhys; dsimp only
  split
  · omega
  · split
    · omega
    · have hmono :
          poolAllocPhys (Nat.max (2 * Nat.max 8 (2 * dirLen)) (dirLen + 1 + a)) ≤
          poolAllocPhys (Nat.max (2 * Nat.max 8 (2 * dirLen)) (dirLen + 1 + b)) :=
        poolAllocPhys_mono (by simp only [Nat.max_def]; repeat (first | split | omega))
      omega

private theorem pathPoolSlots6400_mono_name {dirLen a b : Nat} (h : a ≤ b) :
    pathPoolSlots6400 dirLen a ≤ pathPoolSlots6400 dirLen b := by
  unfold pathPoolSlots6400; dsimp only
  split
  · omega
  · split
    · omega
    · have hmono :
          poolAllocSlots6400 (Nat.max (2 * Nat.max 8 (2 * dirLen)) (dirLen + 1 + a)) ≤
          poolAllocSlots6400 (Nat.max (2 * Nat.max 8 (2 * dirLen)) (dirLen + 1 + b)) :=
        poolAllocSlots6400_mono (by simp only [Nat.max_def]; repeat (first | split | omega))
      omega

/-! ## 2. Shared V5 Callee Pre/Post Helpers -/

private def memcpyUninitPre (dqSrc : Dfrac) (src : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      ⌜src.length = x2.toNat ∧ x0.toNat + x2.toNat ≤ 2 ^ 64 ∧ x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit x0 x2.toNat ∗ ptsTo x1 dqSrc src
  | _ => ⌜False⌝

private def memcpyUninitPost (dqSrc : Dfrac) (src : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0, x1, _], [r0] => ptsTo x0 .full src ∗ ptsTo x1 dqSrc src ∗ ⌜r0 = x0⌝
  | _, _ => ⌜False⌝

private def rdlAllocDeserPre (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) : List (BitVec 64) → SepProp
  | [x0, x1] =>
      ⌜x0.toNat = req ∧ 1 ≤ req ∧ req ≤ 2 ^ 30 ∧
        x1.toNat ≤ 16 ∧ x1.toNat ≤ req ∧
        poolAllocPhys req ≤ remPhys ∧ poolAllocSlots6400 req ≤ remSlots6400⌝ ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  | _ => ⌜False⌝

private def rdlAllocDeserPost (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] =>
      ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧
        r0.toNat + req ≤ USER_VA_LIMIT ∧ r0.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit r0 req ∗ MallocngBlock γ r0 req ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req)
  | _, _ => ⌜False⌝

/-! ## 3. Pooled 3-Slice `slice::concat` (`V5` via `CliV5SliceConcatDecomp`) -/

@[expose] def sliceConcat3NzDeserSpec (γ : GName) (pl : LinkPlacement)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 96 + 4880
  pre := fun rb =>
    let tot := s0.length + s1.length + s2.length
    ⌜rb.x0 = sret ∧ rb.x1 = slicesPtr ∧ rb.x2 = 3#64 ∧
      sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 48 ≤ 2 ^ 64 ∧
      p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧
      p2.toNat + s2.length ≤ 2 ^ 64 ∧
      s0.length ≠ 0 ∧ s1.length ≠ 0 ∧ s2.length ≠ 0 ∧
      tot ≤ 2 ^ 30 ∧
      poolAllocPhys tot ≤ remPhys ∧ poolAllocSlots6400 tot ≤ remSlots6400⌝ ∗
    ptsToUninit sret 24 ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let tot := s0.length + s1.length + s2.length
    RustVecU8Own (MallocngBlock γ) sret .full (s0 ++ s1 ++ s2) ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys tot) (remSlots6400 - poolAllocSlots6400 tot)

#derive_abi_frames sliceConcat3NzDeserSpec

private def sliceConcat3SymAddr (pl : LinkPlacement) (s : Nat) : BitVec 64 :=
  if s == 7 then pl.atomAddr cliSliceConcatAtom.id
  else match cliSliceConcat_hints.callees.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
      match cliSliceConcat_hints.syms.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64

private def sliceConcat3StackOf (s : Nat) : Nat :=
  match s with
  | 7 => cliSliceConcat_hints.frameSize + 4880
  | 2 => 4880
  | _ => 0

private def sliceConcat3AbPred : (ProofLib.V4.AllocaId → BitVec 64) → Prop :=
  ProofLib.Arm64.V4.FrameChunksAbLayout cliSliceConcat_hints.frameSize cliSliceConcat_hints.chunks

private def sliceConcat3Prog : MidProg :=
  MidProg.add MidProg.empty 7 { fn := cliSliceConcat_l2, cc := 0, abPred := sliceConcat3AbPred }

private def sliceConcat3Ext (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) : Arm64EnvCtx :=
  (((Arm64EnvCtx.empty (sliceConcat3SymAddr pl) cliSliceConcat_ccTable).withCallFam
      (α := Dfrac × List (BitVec 8)) 3 4
      (fun p => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 1
        (memcpyUninitPre p.1 p.2) (memcpyUninitPost p.1 p.2))).withCall
    1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp))).withCall
    2 3 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 2 1
      (rdlAllocDeserPre γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400)
      (rdlAllocDeserPost γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400))

private theorem sliceConcat3_block19_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (x0Unused x0 cap bufPtr len : BitVec 64) (F : SepProp)
    (postFn : List (BitVec 64) → SepProp)
    (hPost : (ptsTo x0 .full (leBytes128 (bufPtr ++ cap)) ∗
      ptsTo (x0 + 16#64) .full (leBytes64 len) ∗ F) ⊢ postFn [x0Unused]) :
    (ptsTo (ab 0 + 8#64) .full (leBytes64 cap) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 bufPtr) ∗
      ptsTo (ab 0 + 24#64) .full (Val.encodeLE .w64 (Val.int .w64 len)) ∗
      ptsToUninit (ab 0) 8 ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit x0 16 ∗ ptsToUninit (x0 + 16#64) 8 ∗ F) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased sliceConcat3Prog ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } cliSliceConcat_l2 ab
        (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
          cliSliceConcat_l2.allocas ab ∗ matchGprList 1 rets postFn))
        (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
          cliSliceConcat_l2.allocas ab ∗ matchGprList 1 rets postFn))
        (fun o _ => onExit o) 19 [Val.int .w64 x0Unused, Val.int .w64 x0] := by
  sep_rw [Entails.of_eq (show (ptsTo (ab 0 + 8#64) .full (leBytes64 cap) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 bufPtr)) =
    AtomSep.ptsToU128 (ab 0 + 8#64) .full (bufPtr ++ cap) by
    have h := ptsToU64_pair_to_u128 (ab 0 + 8#64) cap bufPtr
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl] at h; exact h)]
  prog_steps_block
  prog_reclaim
  dsimp only [matchGprList]
  exact Entails.trans (by sep_perm) hPost

private theorem sliceConcat3_wp_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {γ : GName} {ext : Arm64EnvCtx}
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hShim : ext.calls 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)))
    (hAlloc : ext.calls 2 3 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 2 1
      (rdlAllocDeserPre γ pl gid0 ma0 m0 paFloor saFloor (s0.length + s1.length + s2.length) remPhys remSlots6400)
      (rdlAllocDeserPost γ pl gid0 ma0 m0 paFloor saFloor (s0.length + s1.length + s2.length) remPhys remSlots6400)))
    (hMemcpy : ∀ p : Dfrac × List (BitVec 8),
      ext.calls 3 4 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 1
        (memcpyUninitPre p.1 p.2) (memcpyUninitPost p.1 p.2)))
    (hsret24 : sret.toNat + 24 ≤ 2 ^ 64)
    (hp0_bnd : p0.toNat + s0.length ≤ 2 ^ 64)
    (hp1_bnd : p1.toNat + s1.length ≤ 2 ^ 64)
    (hp2_bnd : p2.toNat + s2.length ≤ 2 ^ 64)
    (hz0 : s0.length ≠ 0) (hz1 : s1.length ≠ 0) (hz2 : s2.length ≠ 0)
    (htot_1g : s0.length + s1.length + s2.length ≤ 2 ^ 30)
    (hphys : poolAllocPhys (s0.length + s1.length + s2.length) ≤ remPhys)
    (hslots : poolAllocSlots6400 (s0.length + s1.length + s2.length) ≤ remSlots6400) :
    (ptsToUninit sret 24 ∗
      ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
      ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
      ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
      ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ⊢
      wpProgCall arm64V4Arch .erased sliceConcat3Prog ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 7 0
        [Val.int .w64 sret, Val.int .w64 slicesPtr, Val.int .w64 3#64]
        (fun rets => matchGprList 1 rets fun _ =>
          let tot := s0.length + s1.length + s2.length
          RustVecU8Own (MallocngBlock γ) sret .full (s0 ++ s1 ++ s2) ∗
          ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
          ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
          ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
          ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - poolAllocPhys tot) (remSlots6400 - poolAllocSlots6400 tot)) := by
  let tot := s0.length + s1.length + s2.length
  have htot0 : tot ≠ 0 := by dsimp [tot]; omega
  have htot63 : tot < 2 ^ 63 := by dsimp [tot]; omega
  have htot64 : tot < 2 ^ 64 := by dsimp [tot]; omega
  have hs0_64 : s0.length < 2 ^ 64 := by omega
  have hs1_64 : s1.length < 2 ^ 64 := by omega
  have hs2_64 : s2.length < 2 ^ 64 := by omega
  have hs01_64 : s0.length + s1.length < 2 ^ 64 := by omega
  have hadd01 : BitVec.ofNat 64 s1.length + BitVec.ofNat 64 s0.length =
      BitVec.ofNat 64 (s0.length + s1.length) := by rw [ofNat64_add (by omega), Nat.add_comm]
  have hadd012 : BitVec.ofNat 64 s2.length + BitVec.ofNat 64 (s0.length + s1.length) =
      BitVec.ofNat 64 tot := by rw [ofNat64_add (by dsimp [tot]; omega)]; dsimp [tot]; congr 1; omega
  have hovf1 : ProofLib.V4.evalOvfPred .addU .w64
      (BitVec.ofNat 64 s1.length) (BitVec.ofNat 64 s0.length) = false := by
    simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hs0_64, Nat.mod_eq_of_lt hs1_64, decide_eq_false_iff_not]; omega
  have hovf2 : ProofLib.V4.evalOvfPred .addU .w64
      (BitVec.ofNat 64 s2.length) (BitVec.ofNat 64 (s0.length + s1.length)) = false := by
    simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hs2_64, Nat.mod_eq_of_lt hs01_64, decide_eq_false_iff_not]; omega
  rw [ptsToUninit_add (addr := sret) (m := 16) (n := 8) (by decide +kernel)]
  prog_inline; intro ab _
  prog_alloca_split (ab 0) into [8, 8, 8, 8]
  prog_steps_block
  rw [hovf1]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hadd01]
  prog_steps_block
  rw [hovf2]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hadd012]
  prog_steps_block
  rw [sliceConcat3_sign_zero htot63]; simp only [beq_self_eq_true, ↓reduceIte]
  prog_steps_block
  have htot_ne : BitVec.ofNat 64 tot ≠ 0#64 := ofNat64_ne_zero htot0 htot64
  simp only [beq_iff_eq, htot_ne, ↓reduceIte]
  prog_steps_block
  prog_ext_call! hShim => _
  prog_steps_block
  have htot_nat : (BitVec.ofNat 64 tot).toNat = tot := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
  prog_ext_call! hAlloc => buf
  · refine ⟨htot_nat, by omega, htot_1g, by decide +kernel, by change 1 ≤ _; omega, hphys, hslots⟩
  simp only [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbuf_ne, _, _, hbuf_bnd⟩ => ?_
  prog_steps_block
  simp only [beq_iff_eq, hbuf_ne, ↓reduceIte]
  prog_steps_block
  have hlt0 : (BitVec.ofNat 64 tot).ult (BitVec.ofNat 64 s0.length) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
      Nat.mod_eq_of_lt hs0_64, decide_eq_false_iff_not]; dsimp [tot]; omega
  rw [hlt0]; simp only [Bool.false_eq_true, ↓reduceIte]
  have huninit_split : ptsToUninit buf tot =
      (ptsToUninit buf s0.length ∗
        (ptsToUninit (buf + BitVec.ofNat 64 s0.length) s1.length ∗
          ptsToUninit (buf + BitVec.ofNat 64 s0.length + BitVec.ofNat 64 s1.length) s2.length)) := by
    rw [show tot = s0.length + (s1.length + s2.length) by dsimp [tot]; omega,
      ptsToUninit_add (addr := buf) (m := s0.length) (n := s1.length + s2.length) (by omega),
      ptsToUninit_add (addr := buf + BitVec.ofNat 64 s0.length) (m := s1.length) (n := s2.length) (by omega)]
  rw [show ptsToUninit buf (s0.length + s1.length + s2.length) = ptsToUninit buf tot from rfl,
    huninit_split]
  prog_steps_block
  have hs0_ne : BitVec.ofNat 64 s0.length ≠ 0#64 := ofNat64_ne_zero hz0 hs0_64
  simp only [beq_iff_eq, hs0_ne, ↓reduceIte]
  prog_steps_block
  have hs0_nat : (BitVec.ofNat 64 s0.length).toNat = s0.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs0_64]
  have hs1_nat : (BitVec.ofNat 64 s1.length).toNat = s1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs1_64]
  have hs2_nat : (BitVec.ofNat 64 s2.length).toNat = s2.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs2_64]
  rw [show ptsToUninit buf s0.length =
    ptsToUninit buf (BitVec.ofNat 64 s0.length).toNat by rw [hs0_nat]]
  prog_ext_call! (hMemcpy (dq0, s0)) => _r0
  · exact ⟨hs0_nat.symm, by rw [hs0_nat]; omega, by rw [hs0_nat]; exact hp0_bnd⟩
  prog_steps_block; prog_enter; prog_steps_block
  have hsub1 : BitVec.ofNat 64 tot - BitVec.ofNat 64 s0.length =
      BitVec.ofNat 64 (s1.length + s2.length) := by
    rw [ofNat64_sub (by dsimp [tot]; omega) htot64]; dsimp [tot]; congr 1; omega
  rw [hsub1]
  have hlt1 : (BitVec.ofNat 64 (s1.length + s2.length)).ult (BitVec.ofNat 64 s1.length) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : s1.length + s2.length < 2 ^ 64),
      Nat.mod_eq_of_lt hs1_64, decide_eq_false_iff_not]; omega
  rw [hlt1]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hs1_ne : BitVec.ofNat 64 s1.length ≠ 0#64 := ofNat64_ne_zero hz1 hs1_64
  simp only [beq_iff_eq, hs1_ne, ↓reduceIte]
  prog_steps_block
  have hdst1_bnd : (buf + BitVec.ofNat 64 s0.length).toNat + s1.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, hs0_nat]
    change (buf.toNat + s0.length) % 2 ^ 64 + s1.length ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [show ptsToUninit (buf + BitVec.ofNat 64 s0.length) s1.length =
    ptsToUninit (buf + BitVec.ofNat 64 s0.length) (BitVec.ofNat 64 s1.length).toNat
    by rw [hs1_nat]]
  prog_ext_call! (hMemcpy (dq1, s1)) => _r1
  · exact ⟨hs1_nat.symm, by rw [hs1_nat]; exact hdst1_bnd, by rw [hs1_nat]; exact hp1_bnd⟩
  prog_steps_block; prog_enter; prog_steps_block
  rw [ofNat64_add hs01_64]
  prog_steps_block
  have hsub2 : BitVec.ofNat 64 tot - BitVec.ofNat 64 (s0.length + s1.length) =
      BitVec.ofNat 64 s2.length := by
    rw [ofNat64_sub (by dsimp [tot]; omega) htot64]; dsimp [tot]; congr 1; omega
  rw [hsub2]
  have hlt2 : (BitVec.ofNat 64 s2.length).ult (BitVec.ofNat 64 s2.length) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]; omega
  rw [hlt2]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hs2_ne : BitVec.ofNat 64 s2.length ≠ 0#64 := ofNat64_ne_zero hz2 hs2_64
  simp only [beq_iff_eq, hs2_ne, ↓reduceIte]
  prog_steps_block
  have ha_assoc : buf + BitVec.ofNat 64 s0.length + BitVec.ofNat 64 s1.length =
      buf + BitVec.ofNat 64 (s0.length + s1.length) := by
    rw [BitVec.add_assoc, ofNat64_add hs01_64]
  rw [ha_assoc]
  have hs01_nat : (BitVec.ofNat 64 (s0.length + s1.length)).toNat = s0.length + s1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs01_64]
  have hdst2_bnd : (buf + BitVec.ofNat 64 (s0.length + s1.length)).toNat + s2.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, hs01_nat]
    change (buf.toNat + (s0.length + s1.length)) % 2 ^ 64 + s2.length ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [show ptsToUninit (buf + BitVec.ofNat 64 (s0.length + s1.length)) s2.length =
    ptsToUninit (buf + BitVec.ofNat 64 (s0.length + s1.length)) (BitVec.ofNat 64 s2.length).toNat
    by rw [hs2_nat]]
  prog_ext_call! (hMemcpy (dq2, s2)) => _r2
  · exact ⟨hs2_nat.symm, by rw [hs2_nat]; exact hdst2_bnd, by rw [hs2_nat]; exact hp2_bnd⟩
  prog_steps_block; prog_enter; prog_steps_block
  rw [ofNat64_add htot64]
  refine Entails.trans (by sep_perm)
    (sliceConcat3_block19_ok ab _r2 sret (BitVec.ofNat 64 tot) buf (BitVec.ofNat 64 tot) _ _ ?_)
  have hmerge01 := ptsTo_opt_merge (a := s0) (b := s1) (buf := buf) (by omega)
  have hmerge012 : (ptsTo buf .full (s0 ++ s1) ∗
      ptsTo (buf + BitVec.ofNat 64 (s0.length + s1.length)) .full s2) ⊢
      ptsTo buf .full (s0 ++ s1 ++ s2) := by
    have hl : (s0 ++ s1).length = s0.length + s1.length := List.length_append
    rw [← hl]
    exact ptsTo_opt_merge (a := s0 ++ s1) (b := s2) (buf := buf) (by rw [hl]; omega)
  have hlen012 : (s0 ++ s1 ++ s2).length = tot := by simp only [List.length_append]; rfl
  have hpack := Entails.trans
    (pack_exact_sret (block := MallocngBlock γ) (sret := sret)
      (bufPtr := buf) (bs := s0 ++ s1 ++ s2) hsret24
      (by rw [hlen012]; exact htot63) hbuf_ne (by rw [hlen012]; exact hbuf_bnd))
    cliExactByteVecOwn_to_vec
  simp only [hlen012, htot0, ↓reduceIte] at hpack
  sep_rw [hmerge01]; sep_rw [hmerge012]; sep_rw [hpack]; sep_cancel

theorem slice_concat3_nz_deser_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl)
    (hno_ven : ∀ off, pl.veneerAt cliSliceConcatAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (sliceConcat3NzDeserSpec γ pl sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let req := s0.length + s1.length + s2.length
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliSliceConcatAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers hno_ven)
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplR hrt
  have halloc := pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400
  have hmemcpy : ∀ (p : Dfrac × List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec p.1 p.2) :=
    fun p => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok p.1 p.2 hplR.sym_memcpy)
  have hExt0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
    (sliceConcat3SymAddr pl) cliSliceConcat_ccTable sliceConcat3StackOf
  have hExt1 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Dfrac × List (BitVec 8))
    (sym := 3) (ccId := 4) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p => memcpyUninitSpec p.1 p.2)
    (preFn := fun p => memcpyUninitPre p.1 p.2) (postFn := fun p => memcpyUninitPost p.1 p.2)
    hExt0 (by rfl) (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa [Arm64EnvCtx.empty, sliceConcat3SymAddr, cliSliceConcat_hints] using hmemcpy p)
  have hExt2 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 0) (nRets := 0)
    (abiSpec := rustNoAllocShimSpec)
    (preFn := fun _ => emp) (postFn := fun _ _ => emp) hExt1 (by rfl) (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (by simpa [Arm64EnvCtx.empty, Arm64EnvCtx.withCallFam_symAddr, sliceConcat3SymAddr,
          cliSliceConcat_hints, rustNoAllocShimSym] using hshim)
  have hExt : ProofLib.Arm64.V5.Arm64ExtSound onExit ctx
      (sliceConcat3Ext γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400)
      sliceConcat3StackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 2) (nRets := 1)
      (abiSpec := LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a.rdlAllocDeserReqSpec
        γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400)
      (preFn := rdlAllocDeserPre γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400)
      (postFn := rdlAllocDeserPost γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400)
      hExt2 (by rfl) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (by simpa [Arm64EnvCtx.empty, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
            sliceConcat3SymAddr, cliSliceConcat_hints, rustAllocSym] using halloc)
  have hLinked : Arm64ProgLinked onExit ctx sliceConcat3Prog
      (sliceConcat3Ext γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400)
      sliceConcat3StackOf .sysv :=
    (arm64ProgLinked_empty hExt).add (P := MidProg.empty) (sym := 7)
      (mf := { fn := cliSliceConcat_l2, cc := 0, abPred := sliceConcat3AbPred })
      (by rfl) fun envCtx hSym _ _ hCalls => by
        refine cliSliceConcat_lowerSoundWith onExit pl ctx envCtx 4880
          (fun d => sliceConcat3StackOf d.sym) hcode hven
          (fun d hd => by
            simp only [cliSliceConcat_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
          (fun desc calleeCc sig spec hMem hLk hSig hCall => ?_)
          (fun desc hMem => by
            rw [hSym]; simp only [sliceConcat3Ext, Arm64EnvCtx.withCallFam_symAddr,
              Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty]
            simp only [cliSliceConcat_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl; rfl)
        simp only [cliSliceConcat_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, by
            have hRes := hCalls _ _ calleeCc sig spec hLk hSig hCall
            simpa [sliceConcat3Ext, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr,
              Arm64EnvCtx.empty, sliceConcat3SymAddr, cliSliceConcat_hints] using hRes⟩
  have hShimExt : (sliceConcat3Ext γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400).calls 1 2
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)) :=
    Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hAllocExt : (sliceConcat3Ext γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400).calls 2 3
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 2 1
        (rdlAllocDeserPre γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400)
        (rdlAllocDeserPost γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400)) :=
    Or.inl ⟨rfl, rfl, rfl⟩
  have hMcExt : ∀ p : Dfrac × List (BitVec 8),
      (sliceConcat3Ext γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400).calls 3 4
        (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 1 (memcpyUninitPre p.1 p.2) (memcpyUninitPost p.1 p.2)) :=
    fun p => Or.inr (Or.inr (Arm64EnvCtx.withCallFam_self _ _ _ _ p))
  have hRes := abiCallOk_of_wpProgCall_gpr
    (abiSpec := sliceConcat3NzDeserSpec γ pl sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (nArgs := 3) (nRets := 1) (sym := 7) (ccId := 0) (tp := 0#64)
    hLinked (by rfl) (Nat.le_refl _)
    (fun xs => match xs with
      | [x0, x1, x2] =>
          let tot := s0.length + s1.length + s2.length
          ⌜x0 = sret ∧ x1 = slicesPtr ∧ x2 = 3#64 ∧
            sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 48 ≤ 2 ^ 64 ∧
            p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧
            p2.toNat + s2.length ≤ 2 ^ 64 ∧
            s0.length ≠ 0 ∧ s1.length ≠ 0 ∧ s2.length ≠ 0 ∧
            tot ≤ 2 ^ 30 ∧
            poolAllocPhys tot ≤ remPhys ∧ poolAllocSlots6400 tot ≤ remSlots6400⌝ ∗
          ptsToUninit sret 24 ∗
          ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
          ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
          ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
          ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      | _ => ⌜False⌝)
    (fun _ _ =>
      let tot := s0.length + s1.length + s2.length
      RustVecU8Own (MallocngBlock γ) sret .full (s0 ++ s1 ++ s2) ∗
      ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
      ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
      ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
      ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys tot) (remSlots6400 - poolAllocSlots6400 tot))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2], _ =>
          refine Entails.trans (AtomSep.sepConj_elim_right ctx _) ?_
          refine pure_sepConj_elim_left
            fun ⟨hx0, hx1, hx2, hsret24, _hsl48, hp0_bnd, hp1_bnd, hp2_bnd,
                 hz0, hz1, hz2, htot_1g, hphys, hslots⟩ => ?_
          subst hx0 hx1 hx2
          exact sliceConcat3_wp_ok x0 x1 p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
            gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
            hShimExt hAllocExt hMcExt hsret24 hp0_bnd hp1_bnd hp2_bnd
            hz0 hz1 hz2 htot_1g hphys hslots)
  simpa [sliceConcat3Ext, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr,
    Arm64EnvCtx.empty, sliceConcat3SymAddr] using hRes

private theorem slice_concat3_nz_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (sliceConcat3NzDeserSpec γ pl sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
  slice_concat3_nz_deser_gen_ok hplR (hplK.no_veneers cliSliceConcatAtom.id)
    (Entails.trans hctxS (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hctxS (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel))
    hrt pool sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-! ## 4. `PublicFiles::kyber_pre_key` (`V5` via `CliV5KeygenPubKyberDecomp`) -/

private def kemPubKeyLenPost : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] => ⌜r0 = 1568#64⌝
  | _, _ => ⌜False⌝

private def SliceConcat3Guard (s0 s1 s2 : List (BitVec 8))
    (remPhys remSlots6400 : Nat) (sret slicesPtr p0 p1 p2 x0 x1 x2 : BitVec 64) : Prop :=
  let tot := s0.length + s1.length + s2.length
  x0 = sret ∧ x1 = slicesPtr ∧ x2 = 3#64 ∧
    sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 48 ≤ 2 ^ 64 ∧
    p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧
    p2.toNat + s2.length ≤ 2 ^ 64 ∧
    s0.length ≠ 0 ∧ s1.length ≠ 0 ∧ s2.length ≠ 0 ∧
    tot ≤ 2 ^ 30 ∧
    poolAllocPhys tot ≤ remPhys ∧ poolAllocSlots6400 tot ≤ remSlots6400

private def sliceConcat3CallPre (γ : GName) (pl : LinkPlacement)
    (s0 s1 s2 : List (BitVec 8)) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) : List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      let (sret, slicesPtr, p0, p1, p2) := p
      ⌜SliceConcat3Guard s0 s1 s2 remPhys remSlots6400 sret slicesPtr p0 p1 p2 x0 x1 x2⌝ ∗
      ptsToUninit sret 24 ∗
      ptsToU64 slicesPtr .full p0 ∗ ptsToU64 (slicesPtr + 8#64) .full (BitVec.ofNat 64 s0.length) ∗
      ptsToU64 (slicesPtr + 16#64) .full p1 ∗ ptsToU64 (slicesPtr + 24#64) .full (BitVec.ofNat 64 s1.length) ∗
      ptsToU64 (slicesPtr + 32#64) .full p2 ∗ ptsToU64 (slicesPtr + 40#64) .full (BitVec.ofNat 64 s2.length) ∗
      ptsTo p0 .full s0 ∗ ptsTo p1 .full s1 ∗ ptsTo p2 .full s2 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  | _ => ⌜False⌝

private def sliceConcat3CallPost (γ : GName) (pl : LinkPlacement)
    (s0 s1 s2 : List (BitVec 8)) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ =>
      let (sret, slicesPtr, p0, p1, p2) := p
      let tot := s0.length + s1.length + s2.length
      RustVecU8Own (MallocngBlock γ) sret .full (s0 ++ s1 ++ s2) ∗
      ptsToU64 slicesPtr .full p0 ∗ ptsToU64 (slicesPtr + 8#64) .full (BitVec.ofNat 64 s0.length) ∗
      ptsToU64 (slicesPtr + 16#64) .full p1 ∗ ptsToU64 (slicesPtr + 24#64) .full (BitVec.ofNat 64 s1.length) ∗
      ptsToU64 (slicesPtr + 32#64) .full p2 ∗ ptsToU64 (slicesPtr + 40#64) .full (BitVec.ofNat 64 s2.length) ∗
      ptsTo p0 .full s0 ∗ ptsTo p1 .full s1 ∗ ptsTo p2 .full s2 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys tot) (remSlots6400 - poolAllocSlots6400 tot)

private def rustDeallocDeserPre (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor : Nat)
    (p : BitVec 64 × Nat × Nat × Nat) : List (BitVec 64) → SepProp
  | [x0, _, _] =>
      let (ptr, req, remPhys, remSlots6400) := p
      ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  | _ => ⌜False⌝

private def rustDeallocDeserPost (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor : Nat)
    (p : BitVec 64 × Nat × Nat × Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ =>
      let (_, _, remPhys, remSlots6400) := p
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

private def decimalDeserPre (γ : GName) (pl : LinkPlacement)
    (id : BitVec 32) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (sretPtr : BitVec 64) : List (BitVec 64) → SepProp
  | [x0, x1] =>
      ⌜x0 = sretPtr ∧ x1.truncate 32 = id ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
        DECIMAL_POOL_PHYS ≤ remPhys ∧ DECIMAL_POOL_SLOTS6400 ≤ remSlots6400⌝ ∗
      ptsToUninit sretPtr 24 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  | _ => ⌜False⌝

private def decimalDeserPost (γ : GName) (pl : LinkPlacement)
    (id : BitVec 32) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (sretPtr : BitVec 64) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ =>
      RustVecU8Own (MallocngBlock γ) sretPtr .full (decimalBytes id.toNat) ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - DECIMAL_POOL_PHYS) (remSlots6400 - DECIMAL_POOL_SLOTS6400)

private def PathDeserGuard (dirPtr : BitVec 64) (dirBytes nameBytes : List (BitVec 8))
    (remPhys remSlots6400 : Nat) (sretPtr namePtr x0 x1 x2 x3 x4 : BitVec 64) : Prop :=
  x0 = sretPtr ∧ x1 = dirPtr ∧ x2 = BitVec.ofNat 64 dirBytes.length ∧
    x3 = namePtr ∧ x4 = BitVec.ofNat 64 nameBytes.length ∧
    sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
    dirPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
    dirBytes.length + 1 + nameBytes.length ≤ 8192 ∧
    pathPoolPhys dirBytes.length nameBytes.length ≤ remPhys ∧
    pathPoolSlots6400 dirBytes.length nameBytes.length ≤ remSlots6400

private def pathDeserPre (γ : GName) (pl : LinkPlacement)
    (dirPtr : BitVec 64) (dqDir : Dfrac) (dirBytes nameBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (p : BitVec 64 × BitVec 64) : List (BitVec 64) → SepProp
  | [x0, x1, x2, x3, x4] =>
      let (sretPtr, namePtr) := p
      ⌜PathDeserGuard dirPtr dirBytes nameBytes remPhys remSlots6400 sretPtr namePtr x0 x1 x2 x3 x4⌝ ∗
      ptsToUninit sretPtr 24 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr .full nameBytes ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  | _ => ⌜False⌝

private def pathDeserPost (γ : GName) (pl : LinkPlacement)
    (dirPtr : BitVec 64) (dqDir : Dfrac) (dirBytes nameBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (p : BitVec 64 × BitVec 64) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ =>
      let (sretPtr, namePtr) := p
      RustVecU8Own (MallocngBlock γ) sretPtr .full (pathBytes dirBytes nameBytes) ∗
      ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr .full nameBytes ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - pathPoolPhys dirBytes.length nameBytes.length)
        (remSlots6400 - pathPoolSlots6400 dirBytes.length nameBytes.length)

private def DirPutDeserGuard (dirPtr : BitVec 64)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (remPhys remSlots6400 : Nat) (keyStringPtr valVecPtr x0 x1 x2 : BitVec 64) : Prop :=
  let growReq := 48 * rawVecGrowOneCap changed.length
  x0 = dirPtr ∧ x1 = keyStringPtr ∧ x2 = valVecPtr ∧
    growReq ≤ 2 ^ 30 ∧
    dirPutStringPoolPhys changed.length ≤ remPhys ∧
    dirPutStringPoolSlots6400 changed.length ≤ remSlots6400

private def dirPutStringDeserPre (γ : GName) (pl : LinkPlacement)
    (dirPtr pathPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (p : BitVec 64 × BitVec 64) : List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      let (keyStringPtr, valVecPtr) := p
      ⌜DirPutDeserGuard dirPtr changed remPhys remSlots6400 keyStringPtr valVecPtr x0 x1 x2⌝ ∗
      DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full changed ∗
      RustVecU8Own (MallocngBlock γ) keyStringPtr .full nameBytes ∗
      RustVecU8Own (MallocngBlock γ) valVecPtr .full valBytes ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  | _ => ⌜False⌝

private def dirPutStringDeserPost (γ : GName) (pl : LinkPlacement)
    (dirPtr pathPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (p : BitVec 64 × BitVec 64) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ =>
      let (keyStringPtr, valVecPtr) := p
      DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full
        (LibsignalBinary.Proofs.Cli.StoresDefs.dirUpsert changed nameBytes valBytes) ∗
      ptsToUninit keyStringPtr 24 ∗ ptsToUninit valVecPtr 24 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - dirPutStringPoolPhys changed.length)
        (remSlots6400 - dirPutStringPoolSlots6400 changed.length)

private def pubKyberSymAddr (pl : LinkPlacement) (s : Nat) : BitVec 64 :=
  if s == 13 then pl.atomAddr cliPublicFilesKyberPreKeyAtom.id
  else match cliKeygenPubKyber_hints.callees.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
      match cliKeygenPubKyber_hints.syms.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64

private def pubKyberStackOf (s : Nat) : Nat :=
  match s with
  | 13 => cliKeygenPubKyber_hints.frameSize + (960 + 4960)
  | 2 => 4880
  | 5 => 96 + 4880
  | 6 => 1680
  | 7 => 960 + 4960
  | 8 => 240 + 4960
  | 9 => 240 + 4960
  | _ => 0

private def pubKyberAbPred : (ProofLib.V4.AllocaId → BitVec 64) → Prop :=
  ProofLib.Arm64.V4.FrameChunksAbLayout cliKeygenPubKyber_hints.frameSize cliKeygenPubKyber_hints.chunks

private def pubKyberProg : MidProg :=
  MidProg.add MidProg.empty 13 { fn := cliKeygenPubKyber_l2, cc := 0, abPred := pubKyberAbPred }

private def pubKyberExt (γ : GName) (pl : LinkPlacement)
    (pubDirPtr pathPtr subdirPtr : BitVec 64) (pathLen : Nat) (dqSub : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (subdirBytes : List (BitVec 8)) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : Arm64EnvCtx :=
  let rp3 := remPhys - poolAllocPhys 1568 - poolAllocPhys 1569 - poolAllocPhys 64
  let rs3 := remSlots6400 - poolAllocSlots6400 1568 - poolAllocSlots6400 1569 - poolAllocSlots6400 64
  let rp4 := rp3 - poolAllocPhys 1637
  let rs4 := rs3 - poolAllocSlots6400 1637
  let rp5 := rp4 - DECIMAL_POOL_PHYS
  let rs5 := rs4 - DECIMAL_POOL_SLOTS6400
  let decBs := decimalBytes rec.id.toNat
  let rp6 := rp5 - pathPoolPhys subdirBytes.length decBs.length
  let rs6 := rs5 - pathPoolSlots6400 subdirBytes.length decBs.length
  let fileVal := le32 rec.id ++ rec.publicKey ++ rec.signature
  (((((((((Arm64EnvCtx.empty (pubKyberSymAddr pl) cliKeygenPubKyber_ccTable).withCallFam
      (α := Dfrac × List (BitVec 8)) 3 4
      (fun p => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 1
        (memcpyUninitPre p.1 p.2) (memcpyUninitPost p.1 p.2))).withCallFam
      (α := Nat × Nat × Nat) 2 3
      (fun p => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 2 1
        (rdlAllocDeserPre γ pl gid0 ma0 m0 paFloor saFloor p.1 p.2.1 p.2.2)
        (rdlAllocDeserPost γ pl gid0 ma0 m0 paFloor saFloor p.1 p.2.1 p.2.2))).withCallFam
      (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) 5 4
      (fun p => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 1
        (sliceConcat3CallPre γ pl (le32 rec.id) rec.publicKey rec.signature
          gid0 ma0 m0 paFloor saFloor rp3 rs3 p)
        (sliceConcat3CallPost γ pl (le32 rec.id) rec.publicKey rec.signature
          gid0 ma0 m0 paFloor saFloor rp3 rs3 p))).withCallFam
      (α := BitVec 64 × Nat × Nat × Nat) 6 6
      (fun p => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 6 3 0
        (rustDeallocDeserPre γ pl gid0 ma0 m0 paFloor saFloor p)
        (rustDeallocDeserPost γ pl gid0 ma0 m0 paFloor saFloor p))).withCallFam
      (α := BitVec 64) 7 7
      (fun s => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 7 2 0
        (decimalDeserPre γ pl rec.id gid0 ma0 m0 paFloor saFloor rp4 rs4 s)
        (decimalDeserPost γ pl rec.id gid0 ma0 m0 paFloor saFloor rp4 rs4 s))).withCallFam
      (α := BitVec 64 × BitVec 64) 8 8
      (fun p => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 8 5 0
        (pathDeserPre γ pl subdirPtr dqSub subdirBytes decBs
          gid0 ma0 m0 paFloor saFloor rp5 rs5 p)
        (pathDeserPost γ pl subdirPtr dqSub subdirBytes decBs
          gid0 ma0 m0 paFloor saFloor rp5 rs5 p))).withCallFam
      (α := BitVec 64 × BitVec 64) 9 6
      (fun p => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 6 3 0
        (dirPutStringDeserPre γ pl pubDirPtr pathPtr pathLen changed
          (pathBytes subdirBytes decBs) fileVal gid0 ma0 m0 paFloor saFloor rp6 rs6 p)
        (dirPutStringDeserPost γ pl pubDirPtr pathPtr pathLen changed
          (pathBytes subdirBytes decBs) fileVal gid0 ma0 m0 paFloor saFloor rp6 rs6 p))).withCall
    1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp))).withCall
    0 1 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 0 1 (fun _ => emp) kemPubKeyLenPost)

private theorem pure_left_frame {φ : Prop} {A B C : SepProp}
    (hφ : φ) (h : C ⊢ (A ∗ B)) : C ⊢ ((⌜φ⌝ ∗ A) ∗ B) :=
  Entails.trans h (AtomSep.sepConj_mono (pure_sepConj_intro_left hφ Entails.rfl) Entails.rfl)

private theorem matchGprList0_elim {P : List (BitVec 64) → SepProp} {F Q : SepProp}
    {rets : List Val} (h : rets = [] → (P [] ∗ F) ⊢ Q) :
    (matchGprList 0 rets P ∗ F) ⊢ Q := by
  cases rets with
  | nil => exact h rfl
  | cons _ _ => exact pure_sepConj_elim_left False.elim

private theorem matchGprList1_elim {P : List (BitVec 64) → SepProp} {F Q : SepProp}
    {rets : List Val} (h : ∀ r : BitVec 64, rets = [Val.int .w64 r] → (P [r] ∗ F) ⊢ Q) :
    (matchGprList 1 rets P ∗ F) ⊢ Q := by
  rcases rets with _ | ⟨v, _ | _⟩
  · exact pure_sepConj_elim_left False.elim
  · cases v with
    | int w r =>
      cases w with
      | w64 => exact h r rfl
      | _ => exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim
  · cases v with
    | int w _ =>
      cases w <;> exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim

private theorem ptsTo_to_uninit_u64 (addr v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  have h := AtomSep.IPM.ptsTo_to_uninit (L := AtomSep.IPM.instIpmLogicAtomSep) addr (leBytes64 v)
  simpa [ptsToU64, leBytes64, AsmCore.leBytes64] using h

private theorem bupd_sepConj_both {P1 Q1 P2 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) := by
  refine Entails.trans (AtomSep.sepConj_mono h1 Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  refine Entails.trans (AtomSep.bupd_mono (AtomSep.sepConj_mono Entails.rfl h2)) ?_
  refine Entails.trans (AtomSep.bupd_mono (AtomSep.bupd_frame_l _ _)) ?_
  exact Entails.of_eq (AtomSep.bupd_trans _)

private theorem reclaim_pubKyber_alloca {ab : ProofLib.V4.AllocaId → BitVec 64}
    {v0 v8 v64 v72 v80 : BitVec 64}
    (hab112 : (ab 0).toNat + 112 ≤ 2 ^ 64) :
    (ptsTo (ab 0) .full (leBytes64 v0) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 v8) ∗
      ptsToUninit (ab 0 + 16#64) 24 ∗ ptsToUninit (ab 0 + 40#64) 24 ∗
      ptsToU64 (ab 0 + 64#64) .full v64 ∗ ptsToU64 (ab 0 + 72#64) .full v72 ∗
      ptsToU64 (ab 0 + 80#64) .full v80 ∗ ptsToUninit (ab 0 + 88#64) 24) ⊢
      |==> ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
        cliKeygenPubKyber_l2.allocas ab := by
  have h01 : (ptsTo (ab 0) .full (leBytes64 v0) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 v8)) ⊢
      |==> ptsToUninit (ab 0) 16 := by
    refine Entails.trans (bupd_sepConj_both (ptsTo_to_uninit_u64 (ab 0) v0)
      (ptsTo_to_uninit_u64 (ab 0 + 8#64) v8)) ?_
    refine AtomSep.bupd_mono (Entails.of_eq ?_)
    rw [← ptsToUninit_add (addr := ab 0) (m := 8) (n := 8) (by decide +kernel)]
  have h678 : (ptsToU64 (ab 0 + 64#64) .full v64 ∗ ptsToU64 (ab 0 + 72#64) .full v72 ∗
      ptsToU64 (ab 0 + 80#64) .full v80) ⊢ |==> ptsToUninit (ab 0 + 64#64) 24 := by
    refine Entails.trans (bupd_sepConj_both (ptsTo_to_uninit_u64 (ab 0 + 64#64) v64)
      (bupd_sepConj_both (ptsTo_to_uninit_u64 (ab 0 + 72#64) v72)
        (ptsTo_to_uninit_u64 (ab 0 + 80#64) v80))) ?_
    refine AtomSep.bupd_mono (Entails.of_eq ?_)
    rw [show ab 0 + 72#64 = (ab 0 + 64#64) + 8#64 by bv_omega,
        show ab 0 + 80#64 = ((ab 0 + 64#64) + 8#64) + 8#64 by bv_omega,
        ← ptsToUninit_add (addr := ab 0 + 64#64 + 8#64) (m := 8) (n := 8) (by decide +kernel),
        ← ptsToUninit_add (addr := ab 0 + 64#64) (m := 8) (n := 16) (by decide +kernel)]
  have hmerge : (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 24 ∗
      ptsToUninit (ab 0 + 40#64) 24 ∗ ptsToUninit (ab 0 + 64#64) 24 ∗
      ptsToUninit (ab 0 + 88#64) 24) = ptsToUninit (ab 0) 112 := by
    rw [show ab 0 + 88#64 = (ab 0 + 64#64) + 24#64 by bv_omega,
        ← ptsToUninit_add (addr := ab 0 + 64#64) (m := 24) (n := 24) (by decide +kernel),
        show ab 0 + 64#64 = (ab 0 + 40#64) + 24#64 by bv_omega,
        ← ptsToUninit_add (addr := ab 0 + 40#64) (m := 24) (n := 48) (by decide +kernel),
        show ab 0 + 40#64 = (ab 0 + 16#64) + 24#64 by bv_omega,
        ← ptsToUninit_add (addr := ab 0 + 16#64) (m := 24) (n := 72) (by decide +kernel),
        ← ptsToUninit_add (addr := ab 0) (m := 16) (n := 96) (by decide +kernel)]
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsTo (ab 0) .full (leBytes64 v0) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 v8)) ∗
      (ptsToU64 (ab 0 + 64#64) .full v64 ∗ ptsToU64 (ab 0 + 72#64) .full v72 ∗
        ptsToU64 (ab 0 + 80#64) .full v80)) ∗
      (ptsToUninit (ab 0 + 16#64) 24 ∗ ptsToUninit (ab 0 + 40#64) 24 ∗
        ptsToUninit (ab 0 + 88#64) 24)) ?_
  refine Entails.trans (AtomSep.sepConj_mono (bupd_sepConj_both h01 h678) Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  refine AtomSep.bupd_mono ?_
  change _ ⊢ ⌜(ab 0).toNat + 112 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 112 ∗ emp
  refine pure_sepConj_intro_left hab112 ?_
  rw [← hmerge]
  sep_cancel

private theorem pubKyber_wp_tail_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {γ : GName} {ext : Arm64EnvCtx}
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (sretPtr pubDirPtr pathPtr subdirPtr : BitVec 64) (pathLen : Nat) (dqSub : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (subdirBytes fileVal sretPad40 : List (BitVec 8)) (recId : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 rp4 rs4 : Nat) (F : SepProp)
    (hrp4 : rp4 = remPhys - poolAllocPhys 1568 - poolAllocPhys 1569 - poolAllocPhys 64 - poolAllocPhys 1637)
    (hrs4 : rs4 = remSlots6400 - poolAllocSlots6400 1568 - poolAllocSlots6400 1569 -
      poolAllocSlots6400 64 - poolAllocSlots6400 1637)
    (hDecimal : ∀ s : BitVec 64,
      ext.calls 7 7 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 7 2 0
        (decimalDeserPre γ pl recId gid0 ma0 m0 paFloor saFloor rp4 rs4 s)
        (decimalDeserPost γ pl recId gid0 ma0 m0 paFloor saFloor rp4 rs4 s)))
    (hPath : ∀ sretPtr' namePtr : BitVec 64,
      ext.calls 8 8 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 8 5 0
        (pathDeserPre γ pl subdirPtr dqSub subdirBytes (decimalBytes recId.toNat)
          gid0 ma0 m0 paFloor saFloor (rp4 - DECIMAL_POOL_PHYS) (rs4 - DECIMAL_POOL_SLOTS6400)
          (sretPtr', namePtr))
        (pathDeserPost γ pl subdirPtr dqSub subdirBytes (decimalBytes recId.toNat)
          gid0 ma0 m0 paFloor saFloor (rp4 - DECIMAL_POOL_PHYS) (rs4 - DECIMAL_POOL_SLOTS6400)
          (sretPtr', namePtr))))
    (hDirPut : ∀ keyPtr valPtr : BitVec 64,
      ext.calls 9 6 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 6 3 0
        (dirPutStringDeserPre γ pl pubDirPtr pathPtr pathLen changed
          (pathBytes subdirBytes (decimalBytes recId.toNat)) fileVal
          gid0 ma0 m0 paFloor saFloor
          (rp4 - DECIMAL_POOL_PHYS - pathPoolPhys subdirBytes.length (decimalBytes recId.toNat).length)
          (rs4 - DECIMAL_POOL_SLOTS6400 - pathPoolSlots6400 subdirBytes.length (decimalBytes recId.toNat).length)
          (keyPtr, valPtr))
        (dirPutStringDeserPost γ pl pubDirPtr pathPtr pathLen changed
          (pathBytes subdirBytes (decimalBytes recId.toNat)) fileVal
          gid0 ma0 m0 paFloor saFloor
          (rp4 - DECIMAL_POOL_PHYS - pathPoolPhys subdirBytes.length (decimalBytes recId.toNat).length)
          (rs4 - DECIMAL_POOL_SLOTS6400 - pathPoolSlots6400 subdirBytes.length (decimalBytes recId.toNat).length)
          (keyPtr, valPtr))))
    (hDealloc : ∀ (ptr : BitVec 64) (req rp rs : Nat),
      ext.calls 6 6 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 6 3 0
        (rustDeallocDeserPre γ pl gid0 ma0 m0 paFloor saFloor (ptr, req, rp, rs))
        (rustDeallocDeserPost γ pl gid0 ma0 m0 paFloor saFloor (ptr, req, rp, rs))))
    (hab112 : (ab 0).toNat + 112 ≤ 2 ^ 64)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsretPad40 : sretPad40.length = 40)
    (hsub_bnd : subdirPtr.toNat + subdirBytes.length ≤ 2 ^ 64)
    (hsub64 : subdirBytes.length ≤ 64) (hch256 : changed.length ≤ 256)
    (hphys :
      poolAllocPhys 1568 + poolAllocPhys 1569 + poolAllocPhys 64 + poolAllocPhys 1637 +
        DECIMAL_POOL_PHYS + pathPoolPhys subdirBytes.length 10 +
        dirPutStringPoolPhys changed.length + 4096 ≤ remPhys)
    (hslots :
      poolAllocSlots6400 1568 + poolAllocSlots6400 1569 + poolAllocSlots6400 64 +
        poolAllocSlots6400 1637 + DECIMAL_POOL_SLOTS6400 +
        pathPoolSlots6400 subdirBytes.length 10 +
        dirPutStringPoolSlots6400 changed.length + 4096 ≤ remSlots6400) :
    (⌜(ab 0).toNat + 112 ≤ 2 ^ 64⌝ ∗
      ptsTo (ab 0) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 subdirBytes.length))) ∗
      ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (Val.int .w64 pubDirPtr)) ∗
      RustVecU8Own (MallocngBlock γ) (ab 0 + 16#64) .full fileVal ∗
      ptsToUninit (ab 0 + 40#64) 24 ∗
      ptsToUninit (ab 0 + 64#64) 24 ∗
      ptsToUninit (ab 0 + 88#64) 24 ∗
      ptsToUninit sretPtr 8 ∗ ptsTo (sretPtr + 8#64) .full sretPad40 ∗
      DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full changed ∗
      ptsTo subdirPtr dqSub subdirBytes ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp4 rs4 ∗ F) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased pubKyberProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } cliKeygenPubKyber_l2 ab
        (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
          cliKeygenPubKyber_l2.allocas ab ∗ matchGprList 0 rets fun _ =>
          ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) ∗
          DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full
            (LibsignalBinary.Proofs.Cli.StoresDefs.dirUpsert changed
              (pathBytes subdirBytes (decimalBytes recId.toNat)) fileVal) ∗
          ptsTo subdirPtr dqSub subdirBytes ∗ F ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - pubKyberPoolPhys subdirBytes.length changed.length)
            (remSlots6400 - pubKyberPoolSlots6400 subdirBytes.length changed.length)))
        (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
          cliKeygenPubKyber_l2.allocas ab ∗ matchGprList 0 rets fun _ =>
          ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) ∗
          DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full
            (LibsignalBinary.Proofs.Cli.StoresDefs.dirUpsert changed
              (pathBytes subdirBytes (decimalBytes recId.toNat)) fileVal) ∗
          ptsTo subdirPtr dqSub subdirBytes ∗ F ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - pubKyberPoolPhys subdirBytes.length changed.length)
            (remSlots6400 - pubKyberPoolSlots6400 subdirBytes.length changed.length)))
        (fun o _ => onExit o) 26
        [Val.int .w64 sretPtr, Val.int .w64 (ab 0 + 112#64),
          Val.int .w64 subdirPtr, Val.int .w64 (BitVec.zeroExtend 64 recId)] := by
  have hdec_pos : 1 ≤ (decimalBytes recId.toNat).length := by
    rw [decimalBytes_eq_parse]; exact decimalBytes_length_pos recId.toNat
  have hdec_le10 : (decimalBytes recId.toNat).length ≤ 10 := by
    rw [decimalBytes_eq_parse]; exact decimalBytes_u32_length_le_ten recId.isLt
  have hpp_mono := pathPoolPhys_mono_name (dirLen := subdirBytes.length) hdec_le10
  have hps_mono := pathPoolSlots6400_mono_name (dirLen := subdirBytes.length) hdec_le10
  have hab40_24 : (ab 0 + 40#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change ((ab 0).toNat + 40) % 2 ^ 64 + 24 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hab64_24 : (ab 0 + 64#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change ((ab 0).toNat + 64) % 2 ^ 64 + 24 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hab_m30 : ab 0 + 112#64 - 0x30#64 = ab 0 + 64#64 := by bv_omega
  have hab_md8 : ab 0 + 112#64 + 0xffffffffffffffd8#64 = ab 0 + 72#64 := by bv_omega
  have hab_md0 : ab 0 + 112#64 + 0xffffffffffffffd0#64 = ab 0 + 64#64 := by bv_omega
  have htrunc_id : BitVec.truncate 32 (BitVec.zeroExtend 64 recId) = recId := by
    apply BitVec.eq_of_toNat_eq; simp
  have hDecGuard : ab 0 + 64#64 = ab 0 + 64#64 ∧
      (BitVec.zeroExtend 64 recId).truncate 32 = recId ∧
      (ab 0 + 64#64).toNat + 24 ≤ 2 ^ 64 ∧
      DECIMAL_POOL_PHYS ≤ rp4 ∧ DECIMAL_POOL_SLOTS6400 ≤ rs4 :=
    ⟨rfl, htrunc_id, hab64_24, by omega, by omega⟩
  prog_steps_block
  prog_ext_call! (hDecimal (ab 0 + 64#64)) => _
  refine Entails.trans (by sep_perm)
    (pull_vec_exists (block := MallocngBlock γ) (ptr := ab 0 + 64#64) (dq := .full)
      (bs := decimalBytes recId.toNat)
      fun decCap decPtr _ hdec_le_dcap hdcap63 hdp_ne hdp_bnd => ?_)
  have hdcap_ne : decCap ≠ 0 := by omega
  simp only [hdcap_ne, ↓reduceIte, BitVec.add_assoc,
    show (64#64 : BitVec 64) + 8#64 = 72#64 from rfl,
    show (64#64 : BitVec 64) + 16#64 = 80#64 from rfl]
  rw [show ab 0 + 72#64 = ab 0 + 112#64 + 0xffffffffffffffd8#64 from hab_md8.symm]
  rw [show ab 0 + 80#64 = ab 0 + 112#64 + 0xffffffffffffffd8#64 + 8#64 by bv_omega]
  prog_steps_block
  have hPathGuard : PathDeserGuard subdirPtr subdirBytes (decimalBytes recId.toNat)
      (rp4 - DECIMAL_POOL_PHYS) (rs4 - DECIMAL_POOL_SLOTS6400)
      (ab 0 + 40#64) decPtr (ab 0 + 40#64) subdirPtr (BitVec.ofNat 64 subdirBytes.length)
      decPtr (BitVec.ofNat 64 (decimalBytes recId.toNat).length) :=
    ⟨rfl, rfl, rfl, rfl, rfl, hab40_24, hsub_bnd, by omega, by omega, by omega, by omega⟩
  prog_ext_call (hPath (ab 0 + 40#64) decPtr)
  · dsimp only [ProofLib.V4.V4CallSpec.pre, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      matchGprList, pathDeserPre]
    apply pure_left_frame hPathGuard
    sep_cancel; exact Entails.rfl
  intro rets
  dsimp only [ProofLib.V4.V4CallSpec.post, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, matchGprList]
  refine matchGprList0_elim fun hrets => ?_
  subst hrets
  dsimp only [pathDeserPost, List.reverse_nil, List.nil_append]
  prog_steps_block
  have hgrow_1g : 48 * rawVecGrowOneCap changed.length ≤ 2 ^ 30 := by
    unfold rawVecGrowOneCap; simp only [Nat.max_def]; repeat (first | split | omega)
  have hPutGuard : DirPutDeserGuard pubDirPtr changed
      (rp4 - DECIMAL_POOL_PHYS - pathPoolPhys subdirBytes.length (decimalBytes recId.toNat).length)
      (rs4 - DECIMAL_POOL_SLOTS6400 - pathPoolSlots6400 subdirBytes.length (decimalBytes recId.toNat).length)
      (ab 0 + 40#64) (ab 0 + 16#64) pubDirPtr (ab 0 + 40#64) (ab 0 + 16#64) :=
    ⟨rfl, rfl, rfl, hgrow_1g, by omega, by omega⟩
  prog_ext_call (hDirPut (ab 0 + 40#64) (ab 0 + 16#64))
  · dsimp only [ProofLib.V4.V4CallSpec.pre, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      matchGprList, dirPutStringDeserPre]
    apply pure_left_frame hPutGuard
    sep_cancel; exact Entails.rfl
  intro rets
  dsimp only [ProofLib.V4.V4CallSpec.post, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, matchGprList]
  refine matchGprList0_elim fun hrets => ?_
  subst hrets
  dsimp only [dirPutStringDeserPost, List.reverse_nil, List.nil_append]
  rw [show ab 0 + 64#64 = ab 0 + 112#64 + 0xffffffffffffffd0#64 from hab_md0.symm]
  prog_steps_block
  have hdcap_bv_ne : BitVec.ofNat 64 decCap ≠ 0#64 := ofNat64_ne_zero hdcap_ne (by omega)
  simp only [beq_iff_eq, hdcap_bv_ne, ↓reduceIte]
  prog_steps_block
  refine forget_ptsTo_goal (addr := decPtr) (bs := decimalBytes recId.toNat)
    (n := (decimalBytes recId.toNat).length) rfl (by sep_cancel; exact Entails.rfl) ?_
  have hdec_merge : (ptsToUninit decPtr (decimalBytes recId.toNat).length ∗
      ptsToUninit (decPtr + BitVec.ofNat 64 (decimalBytes recId.toNat).length)
        (decCap - (decimalBytes recId.toNat).length)) =
      ptsToUninit decPtr decCap := by
    rw [← ptsToUninit_add (addr := decPtr) (m := (decimalBytes recId.toNat).length)
          (n := decCap - (decimalBytes recId.toNat).length) (by omega),
        Nat.add_sub_of_le hdec_le_dcap]
  sep_rw [Entails.of_eq hdec_merge]
  let rp7 := rp4 - DECIMAL_POOL_PHYS -
    pathPoolPhys subdirBytes.length (decimalBytes recId.toNat).length - dirPutStringPoolPhys changed.length
  let rs7 := rs4 - DECIMAL_POOL_SLOTS6400 -
    pathPoolSlots6400 subdirBytes.length (decimalBytes recId.toNat).length - dirPutStringPoolSlots6400 changed.length
  have hD4G : decPtr = decPtr ∧ decPtr ≠ 0#64 := ⟨rfl, hdp_ne⟩
  prog_ext_call (hDealloc decPtr decCap rp7 rs7)
  · dsimp only [ProofLib.V4.V4CallSpec.pre, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      matchGprList, rustDeallocDeserPre]
    apply pure_left_frame hD4G
    sep_cancel; exact Entails.rfl
  intro rets
  dsimp only [ProofLib.V4.V4CallSpec.post, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, matchGprList]
  refine matchGprList0_elim fun hrets => ?_
  subst hrets
  dsimp only [rustDeallocDeserPost, List.reverse_nil, List.nil_append]
  prog_steps_block; prog_enter; prog_steps_block
  rw [hab_md0, hab_md8, show ab 0 + 72#64 + 8#64 = ab 0 + 80#64 by bv_omega,
      show Val.encodeLE .w64 (Val.int .w64 0xfffffffffffffffe#64) =
        leBytes64 0xfffffffffffffffe#64 from rfl]
  dsimp only [matchGprList]
  have hheap_final :
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp7 rs7 ⊢
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - pubKyberPoolPhys subdirBytes.length changed.length)
          (remSlots6400 - pubKyberPoolSlots6400 subdirBytes.length changed.length) :=
    deserHeap0_mono γ pl
      (by dsimp only [rp7, pubKyberPoolPhys]; omega)
      (by dsimp only [rs7, pubKyberPoolSlots6400]; omega)
  have hres_pack :
      (ptsTo sretPtr .full (leBytes64 0xfffffffffffffffe#64) ∗ ptsTo (sretPtr + 8#64) .full sretPad40) ⊢
      ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) := by
    dsimp only [ResultNeg2AnyErrOwn, ptsToU64, resultOkNeg2Word]
    refine Entails.trans ?_ (sepExists_intro _ sretPad40)
    exact pure_sepConj_intro_left ⟨hsret48, by decide +kernel, hsretPad40⟩ (by sep_cancel)
  have halloc_rec := reclaim_pubKyber_alloca (ab := ab)
    (v0 := BitVec.ofNat 64 subdirBytes.length) (v8 := pubDirPtr)
    (v64 := BitVec.ofNat 64 decCap) (v72 := decPtr)
    (v80 := BitVec.ofNat 64 (decimalBytes recId.toNat).length) hab112
  refine Entails.trans ?_ (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono Entails.rfl))
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0) .full (leBytes64 (BitVec.ofNat 64 subdirBytes.length)) ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 pubDirPtr) ∗
        ptsToUninit (ab 0 + 16#64) 24 ∗ ptsToUninit (ab 0 + 40#64) 24 ∗
        ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 decCap) ∗
        ptsToU64 (ab 0 + 72#64) .full decPtr ∗
        ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (decimalBytes recId.toNat).length) ∗
        ptsToUninit (ab 0 + 88#64) 24) ∗
      ((ptsTo sretPtr .full (leBytes64 0xfffffffffffffffe#64) ∗
          ptsTo (sretPtr + 8#64) .full sretPad40) ∗
        DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full
          (LibsignalBinary.Proofs.Cli.StoresDefs.dirUpsert changed
            (pathBytes subdirBytes (decimalBytes recId.toNat)) fileVal) ∗
        ptsTo subdirPtr dqSub subdirBytes ∗ F ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp7 rs7)) ?_
  refine AtomSep.sepConj_mono halloc_rec ?_
  sep_rw [hheap_final]; sep_rw [hres_pack]; sep_cancel

private theorem pubKyber_wp_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {γ : GName} {ext : Arm64EnvCtx}
    (x8Unused sretPtr pubDirPtr pathPtr subdirPtr recPtr : BitVec 64) (pathLen : Nat)
    (dqSub dqRec : Dfrac) (changed : List (List (BitVec 8) × List (BitVec 8)))
    (subdirBytes : List (BitVec 8)) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hKlen : ext.calls 0 1 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 0 1 (fun _ => emp) kemPubKeyLenPost))
    (hShim : ext.calls 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)))
    (hAlloc : ∀ req rp rs : Nat,
      ext.calls 2 3 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 2 1
        (rdlAllocDeserPre γ pl gid0 ma0 m0 paFloor saFloor req rp rs)
        (rdlAllocDeserPost γ pl gid0 ma0 m0 paFloor saFloor req rp rs)))
    (hMemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      ext.calls 3 4 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 1
        (memcpyUninitPre dq src) (memcpyUninitPost dq src)))
    (hConcat3 : ∀ sret slicesPtr p0 p1 p2 : BitVec 64,
      ext.calls 5 4 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 1
        (sliceConcat3CallPre γ pl (le32 rec.id) rec.publicKey rec.signature gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 1569 - poolAllocPhys 64)
          (remSlots6400 - poolAllocSlots6400 1568 - poolAllocSlots6400 1569 - poolAllocSlots6400 64)
          (sret, slicesPtr, p0, p1, p2))
        (sliceConcat3CallPost γ pl (le32 rec.id) rec.publicKey rec.signature gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 1569 - poolAllocPhys 64)
          (remSlots6400 - poolAllocSlots6400 1568 - poolAllocSlots6400 1569 - poolAllocSlots6400 64)
          (sret, slicesPtr, p0, p1, p2))))
    (hDealloc : ∀ (ptr : BitVec 64) (req rp rs : Nat),
      ext.calls 6 6 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 6 3 0
        (rustDeallocDeserPre γ pl gid0 ma0 m0 paFloor saFloor (ptr, req, rp, rs))
        (rustDeallocDeserPost γ pl gid0 ma0 m0 paFloor saFloor (ptr, req, rp, rs))))
    (hDecimal : ∀ s : BitVec 64,
      ext.calls 7 7 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 7 2 0
        (decimalDeserPre γ pl rec.id gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 1569 - poolAllocPhys 64 - poolAllocPhys 1637)
          (remSlots6400 - poolAllocSlots6400 1568 - poolAllocSlots6400 1569 -
            poolAllocSlots6400 64 - poolAllocSlots6400 1637) s)
        (decimalDeserPost γ pl rec.id gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 1569 - poolAllocPhys 64 - poolAllocPhys 1637)
          (remSlots6400 - poolAllocSlots6400 1568 - poolAllocSlots6400 1569 -
            poolAllocSlots6400 64 - poolAllocSlots6400 1637) s)))
    (hPath : ∀ sretPtr' namePtr : BitVec 64,
      ext.calls 8 8 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 8 5 0
        (pathDeserPre γ pl subdirPtr dqSub subdirBytes (decimalBytes rec.id.toNat)
          gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 1569 - poolAllocPhys 64 -
            poolAllocPhys 1637 - DECIMAL_POOL_PHYS)
          (remSlots6400 - poolAllocSlots6400 1568 - poolAllocSlots6400 1569 -
            poolAllocSlots6400 64 - poolAllocSlots6400 1637 - DECIMAL_POOL_SLOTS6400)
          (sretPtr', namePtr))
        (pathDeserPost γ pl subdirPtr dqSub subdirBytes (decimalBytes rec.id.toNat)
          gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 1569 - poolAllocPhys 64 -
            poolAllocPhys 1637 - DECIMAL_POOL_PHYS)
          (remSlots6400 - poolAllocSlots6400 1568 - poolAllocSlots6400 1569 -
            poolAllocSlots6400 64 - poolAllocSlots6400 1637 - DECIMAL_POOL_SLOTS6400)
          (sretPtr', namePtr))))
    (hDirPut : ∀ keyPtr valPtr : BitVec 64,
      ext.calls 9 6 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 6 3 0
        (dirPutStringDeserPre γ pl pubDirPtr pathPtr pathLen changed
          (pathBytes subdirBytes (decimalBytes rec.id.toNat))
          (le32 rec.id ++ rec.publicKey ++ rec.signature)
          gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 1569 - poolAllocPhys 64 -
            poolAllocPhys 1637 - DECIMAL_POOL_PHYS -
            pathPoolPhys subdirBytes.length (decimalBytes rec.id.toNat).length)
          (remSlots6400 - poolAllocSlots6400 1568 - poolAllocSlots6400 1569 -
            poolAllocSlots6400 64 - poolAllocSlots6400 1637 - DECIMAL_POOL_SLOTS6400 -
            pathPoolSlots6400 subdirBytes.length (decimalBytes rec.id.toNat).length)
          (keyPtr, valPtr))
        (dirPutStringDeserPost γ pl pubDirPtr pathPtr pathLen changed
          (pathBytes subdirBytes (decimalBytes rec.id.toNat))
          (le32 rec.id ++ rec.publicKey ++ rec.signature)
          gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 1569 - poolAllocPhys 64 -
            poolAllocPhys 1637 - DECIMAL_POOL_PHYS -
            pathPoolPhys subdirBytes.length (decimalBytes rec.id.toNat).length)
          (remSlots6400 - poolAllocSlots6400 1568 - poolAllocSlots6400 1569 -
            poolAllocSlots6400 64 - poolAllocSlots6400 1637 - DECIMAL_POOL_SLOTS6400 -
            pathPoolSlots6400 subdirBytes.length (decimalBytes rec.id.toNat).length)
          (keyPtr, valPtr))))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsub_bnd : subdirPtr.toNat + subdirBytes.length ≤ 2 ^ 64)
    (hsub64 : subdirBytes.length ≤ 64) (hch256 : changed.length ≤ 256)
    (ekRaw : List (BitVec 8)) (hpk_eq : rec.publicKey = 8#8 :: ekRaw) (hek_len : ekRaw.length = 1568)
    (hsig_len : rec.signature.length = 64)
    (hphys :
      poolAllocPhys 1568 + poolAllocPhys 1569 + poolAllocPhys 64 + poolAllocPhys 1637 +
        DECIMAL_POOL_PHYS + pathPoolPhys subdirBytes.length 10 +
        dirPutStringPoolPhys changed.length + 4096 ≤ remPhys)
    (hslots :
      poolAllocSlots6400 1568 + poolAllocSlots6400 1569 + poolAllocSlots6400 64 +
        poolAllocSlots6400 1637 + DECIMAL_POOL_SLOTS6400 +
        pathPoolSlots6400 subdirBytes.length 10 +
        dirPutStringPoolSlots6400 changed.length + 4096 ≤ remSlots6400) :
    (ptsToUninit sretPtr 48 ∗
      DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full changed ∗
      ptsTo subdirPtr dqSub subdirBytes ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ⊢
      wpProgCall arm64V4Arch .erased pubKyberProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 13 0
        [Val.int .w64 x8Unused, Val.int .w64 sretPtr, Val.int .w64 pubDirPtr,
          Val.int .w64 subdirPtr, Val.int .w64 (BitVec.ofNat 64 subdirBytes.length),
          Val.int .w64 recPtr]
        (fun rets => matchGprList 0 rets fun _ =>
          ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) ∗
          DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full
            (LibsignalBinary.Proofs.Cli.StoresDefs.dirUpsert changed
              (pathBytes subdirBytes (decimalBytes rec.id.toNat))
              (le32 rec.id ++ rec.publicKey ++ rec.signature)) ∗
          ptsTo subdirPtr dqSub subdirBytes ∗
          SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - pubKyberPoolPhys subdirBytes.length changed.length)
            (remSlots6400 - pubKyberPoolSlots6400 subdirBytes.length changed.length)) := by
  have hpk_len : rec.publicKey.length = 1569 := by rw [hpk_eq]; simp [hek_len]
  have hle32_len : (le32 rec.id).length = 4 := rfl
  sep_rw [open_spk_pub_sig (block := MallocngBlock γ) (ptr := recPtr) (dq := dqRec) (rec := rec)]
  simp only [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun pad4 => sepExists_elim fun pkCap => sepExists_elim fun pkPtr =>
    sepExists_elim fun sigCap => sepExists_elim fun sigPtr => ?_
  simp only [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun
    ⟨hrec88, hpad4_len, hpk24, hpk_le_cap, hpkcap63, hpk_ne, hpk_bnd,
     hsig24, hsig_le_cap, hsigcap63, hsig_ne, hsig_bnd⟩ => ?_
  have hpkcap_ne : pkCap ≠ 0 := by omega
  have hsigcap_ne : sigCap ≠ 0 := by omega
  simp only [hpkcap_ne, hsigcap_ne, ↓reduceIte, hsig_len, hpk_len]
  have hpk_cons : ptsTo pkPtr dqRec rec.publicKey =
      (ptsTo pkPtr dqRec [8#8] ∗ ptsTo (pkPtr + 1#64) dqRec ekRaw) := by
    rw [hpk_eq]
    change ptsTo pkPtr dqRec ([8#8] ++ ekRaw) = _
    rw [ptsTo_append (by simp [hek_len])]; rfl
  rw [hpk_cons]
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 40) (by decide +kernel)]
  refine mat_uninit_goal (sretPtr + 8#64) 40 (by sep_cancel; exact Entails.rfl)
    fun sretPad40 hsretPad40 => ?_
  prog_inline; intro ab _
  prog_alloca_split (ab 0) into [8, 8, 24, 4, 20, 8, 8, 8, 8, 8, 8]
  refine pull_pure_mid (φ := (ab 0).toNat + 112 ≤ 2 ^ 64) (by sep_cancel; exact Entails.rfl) fun hab112 => ?_
  prog_steps_block; prog_steps_block
  simp only [List.getElem_cons_zero,
    show (BitVec.zeroExtend 64 8#8 != 8#64) = false by decide +kernel,
    Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  -- Block 2: call kemPublicKeyLengthSym
  prog_ext_call! hKlen => klen
  refine pure_sepConj_elim_left fun hklen_eq => ?_
  subst hklen_eq
  prog_steps_block; prog_steps_block; prog_steps_block; prog_steps_block
  -- Block 5: shim + alloc(1568, 1) -> ptr26
  prog_ext_call! hShim => _
  prog_steps_block
  have hAlloc1G : (1568#64 : BitVec 64).toNat = 1568 ∧ 1 ≤ 1568 ∧ 1568 ≤ 2 ^ 30 ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ 1568 ∧
      poolAllocPhys 1568 ≤ remPhys ∧ poolAllocSlots6400 1568 ≤ remSlots6400 :=
    ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by omega, by omega⟩
  prog_ext_call! (hAlloc 1568 remPhys remSlots6400) => ptr26
  simp only [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hp26_ne, _, _, hp26_bnd⟩ => ?_
  prog_steps_block
  simp only [beq_iff_eq, hp26_ne, ↓reduceIte]
  prog_steps_block
  -- Block 6: memcpy(ptr26, pkPtr + 1, 1568)
  have hpk1_bnd : (pkPtr + 1#64).toNat + 1568 ≤ 2 ^ 64 := by bv_omega
  have hMc1G : ekRaw.length = (1568#64 : BitVec 64).toNat ∧
      ptr26.toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (pkPtr + 1#64).toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨hek_len, hp26_bnd, hpk1_bnd⟩
  rw [show ptsToUninit ptr26 1568 = ptsToUninit ptr26 (1568#64 : BitVec 64).toNat from rfl]
  prog_ext_call! (hMemcpy dqRec ekRaw) => _r1
  prog_steps_block; prog_steps_block
  -- Block 15: shim + alloc(1569, 1) -> ptr27
  let rp1 := remPhys - poolAllocPhys 1568
  let rs1 := remSlots6400 - poolAllocSlots6400 1568
  prog_ext_call! hShim => _
  prog_steps_block
  have hAlloc2G : (1569#64 : BitVec 64).toNat = 1569 ∧ 1 ≤ 1569 ∧ 1569 ≤ 2 ^ 30 ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ 1569 ∧
      poolAllocPhys 1569 ≤ rp1 ∧ poolAllocSlots6400 1569 ≤ rs1 :=
    ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by omega, by omega⟩
  prog_ext_call (hAlloc 1569 rp1 rs1)
  · dsimp only [ProofLib.V4.V4CallSpec.pre, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      matchGprList, rdlAllocDeserPre]
    apply pure_left_frame hAlloc2G
    sep_cancel; exact Entails.rfl
  intro rets
  dsimp only [ProofLib.V4.V4CallSpec.post, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, matchGprList]
  refine matchGprList1_elim fun ptr27 hrets => ?_
  subst hrets
  dsimp only [rdlAllocDeserPost, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  simp only [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hp27_ne, _, _, hp27_bnd⟩ => ?_
  prog_steps_block
  simp only [beq_iff_eq, hp27_ne, ↓reduceIte]
  rw [ptsToUninit_add (addr := ptr27) (m := 1) (n := 1568) (by decide +kernel)]
  prog_steps_block; prog_steps_block
  -- Block 17: memcpy(ptr27 + 1, ptr26, 1568)
  have hp27_1_bnd : (ptr27 + 1#64).toNat + 1568 ≤ 2 ^ 64 := by bv_omega
  have hMc2G : ekRaw.length = (1568#64 : BitVec 64).toNat ∧
      (ptr27 + 1#64).toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      ptr26.toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨hek_len, hp27_1_bnd, hp26_bnd⟩
  rw [show ptsToUninit (ptr27 + 1#64) 1568 =
      ptsToUninit (ptr27 + 1#64) (1568#64 : BitVec 64).toNat from rfl]
  prog_ext_call! (hMemcpy .full ekRaw) => _r2
  have hptr27_join :
      (ptsTo ptr27 .full [8#8] ∗ ptsTo (ptr27 + 1#64) .full ekRaw) =
        ptsTo ptr27 .full rec.publicKey := by
    rw [hpk_eq]
    change _ = ptsTo ptr27 .full ([8#8] ++ ekRaw)
    rw [ptsTo_append (by simp [hek_len])]; rfl
  sep_rw [Entails.of_eq hptr27_join]
  prog_steps_block; prog_enter; prog_steps_block
  -- Block 19: shim + alloc(64, 1) -> ptr20
  let rp2 := rp1 - poolAllocPhys 1569
  let rs2 := rs1 - poolAllocSlots6400 1569
  prog_ext_call! hShim => _
  prog_steps_block
  have hAlloc3G : (64#64 : BitVec 64).toNat = 64 ∧ 1 ≤ 64 ∧ 64 ≤ 2 ^ 30 ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ 64 ∧
      poolAllocPhys 64 ≤ rp2 ∧ poolAllocSlots6400 64 ≤ rs2 :=
    ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by omega, by omega⟩
  prog_ext_call (hAlloc 64 rp2 rs2)
  · dsimp only [ProofLib.V4.V4CallSpec.pre, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      matchGprList, rdlAllocDeserPre]
    apply pure_left_frame hAlloc3G
    sep_cancel; exact Entails.rfl
  intro rets
  dsimp only [ProofLib.V4.V4CallSpec.post, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, matchGprList]
  refine matchGprList1_elim fun ptr20 hrets => ?_
  subst hrets
  dsimp only [rdlAllocDeserPost, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  simp only [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hp20_ne, _, _, hp20_bnd⟩ => ?_
  prog_steps_block
  simp only [beq_iff_eq, hp20_ne, ↓reduceIte]
  prog_steps_block
  -- Block 20: memcpy(ptr20, sigPtr, 64)
  have hMc3G : rec.signature.length = (64#64 : BitVec 64).toNat ∧
      ptr20.toNat + (64#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      sigPtr.toNat + (64#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨hsig_len, hp20_bnd, by omega⟩
  rw [show ptsToUninit ptr20 64 = ptsToUninit ptr20 (64#64 : BitVec 64).toNat from rfl]
  prog_ext_call! (hMemcpy dqRec rec.signature) => _r3
  prog_steps_block
  -- Block 22: already wrote rec.id (w32 @ ab 0 + 40) + 3-slice array (@ ab 0 + 64..112), call slice_concat3
  have hab16_24 : (ab 0 + 16#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change ((ab 0).toNat + 16) % 2 ^ 64 + 24 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hab40_4 : (ab 0 + 40#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change ((ab 0).toNat + 40) % 2 ^ 64 + 4 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hab64_48 : (ab 0 + 64#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change ((ab 0).toNat + 64) % 2 ^ 64 + 48 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have htot_1637 : (le32 rec.id).length + rec.publicKey.length + rec.signature.length = 1637 := by
    omega
  let rp3 := rp2 - poolAllocPhys 64
  let rs3 := rs2 - poolAllocSlots6400 64
  have hCatG : SliceConcat3Guard (le32 rec.id) rec.publicKey rec.signature rp3 rs3
      (ab 0 + 16#64) (ab 0 + 64#64) (ab 0 + 40#64) ptr27 ptr20
      (ab 0 + 16#64) (ab 0 + 64#64) 3#64 :=
    ⟨rfl, rfl, rfl, hab16_24, hab64_48, by rw [hle32_len]; exact hab40_4,
      by rw [hpk_len]; exact hp27_bnd, by rw [hsig_len]; exact hp20_bnd,
      by omega, by omega, by omega, by omega,
      by rw [htot_1637]; dsimp only [rp3, rp2, rp1]; omega,
      by rw [htot_1637]; dsimp only [rs3, rs2, rs1]; omega⟩
  prog_ext_call (hConcat3 (ab 0 + 16#64) (ab 0 + 64#64) (ab 0 + 40#64) ptr27 ptr20)
  · dsimp only [ProofLib.V4.V4CallSpec.pre, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      matchGprList, sliceConcat3CallPre]
    apply pure_left_frame hCatG
    have hEnc64 (a x : BitVec 64) :
        ptsTo a .full (Val.encodeLE .w64 (Val.int .w64 x)) = ptsToU64 a .full x := rfl
    rw [hle32_len, hpk_len, hsig_len,
        show Val.encodeLE .w32 (Val.int .w32 rec.id) = le32 rec.id by
          simp [Val.encodeLE, le32, AsmCore.leBytes32],
        show ab 0 + 72#64 = ab 0 + 64#64 + 8#64 by bv_omega,
        show ab 0 + 80#64 = ab 0 + 64#64 + 16#64 by bv_omega,
        show ab 0 + 88#64 = ab 0 + 64#64 + 24#64 by bv_omega,
        show ab 0 + 96#64 = ab 0 + 64#64 + 32#64 by bv_omega,
        show ab 0 + 104#64 = ab 0 + 64#64 + 40#64 by bv_omega,
        hEnc64 (ab 0 + 64#64), hEnc64 (ab 0 + 64#64 + 8#64), hEnc64 (ab 0 + 64#64 + 16#64),
        hEnc64 (ab 0 + 64#64 + 24#64), hEnc64 (ab 0 + 64#64 + 32#64), hEnc64 (ab 0 + 64#64 + 40#64)]
    sep_cancel; exact Entails.rfl
  intro rets
  dsimp only [ProofLib.V4.V4CallSpec.post, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, matchGprList]
  refine matchGprList1_elim fun _r4 hrets => ?_
  subst hrets
  dsimp only [sliceConcat3CallPost, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rw [htot_1637]
  prog_steps_block; prog_steps_block
  -- Block 23: dealloc(ptr20, 64, 1)
  let rp4 := rp3 - poolAllocPhys 1637
  let rs4 := rs3 - poolAllocSlots6400 1637
  refine forget_ptsTo_goal (addr := ptr20) (bs := rec.signature) (n := 64) hsig_len
    (by sep_cancel; exact Entails.rfl) ?_
  have hD1G : ptr20 = ptr20 ∧ ptr20 ≠ 0#64 := ⟨rfl, hp20_ne⟩
  prog_ext_call (hDealloc ptr20 64 rp4 rs4)
  · dsimp only [ProofLib.V4.V4CallSpec.pre, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      matchGprList, rustDeallocDeserPre]
    apply pure_left_frame hD1G
    sep_cancel; exact Entails.rfl
  intro rets
  dsimp only [ProofLib.V4.V4CallSpec.post, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, matchGprList]
  refine matchGprList0_elim fun hrets => ?_
  subst hrets
  dsimp only [rustDeallocDeserPost, List.reverse_nil, List.nil_append]
  prog_steps_block
  -- Block 24: dealloc(ptr27, 1569, 1)
  refine forget_ptsTo_goal (addr := ptr27) (bs := rec.publicKey) (n := 1569) hpk_len
    (by sep_cancel; exact Entails.rfl) ?_
  have hD2G : ptr27 = ptr27 ∧ ptr27 ≠ 0#64 := ⟨rfl, hp27_ne⟩
  prog_ext_call (hDealloc ptr27 1569 rp4 rs4)
  · dsimp only [ProofLib.V4.V4CallSpec.pre, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      matchGprList, rustDeallocDeserPre]
    apply pure_left_frame hD2G
    sep_cancel; exact Entails.rfl
  intro rets
  dsimp only [ProofLib.V4.V4CallSpec.post, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, matchGprList]
  refine matchGprList0_elim fun hrets => ?_
  subst hrets
  dsimp only [rustDeallocDeserPost, List.reverse_nil, List.nil_append]
  prog_steps_block; prog_steps_block
  -- Block 25: dealloc(ptr26, 1568, 1) + forget ab 0 + 40 and ab 0 + 64..112
  refine forget_ptsTo_goal (addr := ptr26) (bs := ekRaw) (n := 1568) hek_len
    (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_goal (addr := ab 0 + 40#64) (bs := le32 rec.id) (n := 4) hle32_len
    (by sep_cancel; exact Entails.rfl) ?_
  refine forget_u64_goal (addr := ab 0 + 64#64) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_u64_goal (addr := ab 0 + 64#64 + 8#64) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_u64_goal (addr := ab 0 + 64#64 + 16#64) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_u64_goal (addr := ab 0 + 64#64 + 24#64) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_u64_goal (addr := ab 0 + 64#64 + 32#64) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_u64_goal (addr := ab 0 + 64#64 + 40#64) (by sep_cancel; exact Entails.rfl) ?_
  have hD3G : ptr26 = ptr26 ∧ ptr26 ≠ 0#64 := ⟨rfl, hp26_ne⟩
  prog_ext_call (hDealloc ptr26 1568 rp4 rs4)
  · dsimp only [ProofLib.V4.V4CallSpec.pre, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      matchGprList, rustDeallocDeserPre]
    apply pure_left_frame hD3G
    sep_cancel; exact Entails.rfl
  intro rets
  dsimp only [ProofLib.V4.V4CallSpec.post, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, matchGprList]
  refine matchGprList0_elim fun hrets => ?_
  subst hrets
  dsimp only [rustDeallocDeserPost, List.reverse_nil, List.nil_append]
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
    ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD]
  -- Merge reclaimed uninit slots for ab 0 + 40 (24B), ab 0 + 64 (24B), ab 0 + 88 (24B)
  have hrec40 : (ptsToUninit (ab 0 + 40#64) 4 ∗ ptsToUninit (ab 0 + 44#64) 20) =
      ptsToUninit (ab 0 + 40#64) 24 := by
    rw [show ab 0 + 44#64 = (ab 0 + 40#64) + 4#64 by bv_omega,
        ← ptsToUninit_add (addr := ab 0 + 40#64) (m := 4) (n := 20) (by decide +kernel)]
  have hrec64 : (ptsToUninit (ab 0 + 64#64) 8 ∗
      ptsToUninit (ab 0 + 64#64 + 8#64) 8 ∗
      ptsToUninit (ab 0 + 64#64 + 16#64) 8) = ptsToUninit (ab 0 + 64#64) 24 := by
    rw [show ab 0 + 64#64 + 16#64 = (ab 0 + 64#64 + 8#64) + 8#64 by bv_omega,
        ← ptsToUninit_add (addr := ab 0 + 64#64 + 8#64) (m := 8) (n := 8) (by decide +kernel),
        ← ptsToUninit_add (addr := ab 0 + 64#64) (m := 8) (n := 16) (by decide +kernel)]
  have hab_rec88 : (ptsToUninit (ab 0 + 64#64 + 24#64) 8 ∗
      ptsToUninit (ab 0 + 64#64 + 32#64) 8 ∗
      ptsToUninit (ab 0 + 64#64 + 40#64) 8) = ptsToUninit (ab 0 + 88#64) 24 := by
    rw [show ab 0 + 64#64 + 24#64 = ab 0 + 88#64 by bv_omega,
        show ab 0 + 64#64 + 32#64 = (ab 0 + 88#64) + 8#64 by bv_omega,
        show ab 0 + 64#64 + 40#64 = ((ab 0 + 88#64) + 8#64) + 8#64 by bv_omega,
        ← ptsToUninit_add (addr := ab 0 + 88#64 + 8#64) (m := 8) (n := 8) (by decide +kernel),
        ← ptsToUninit_add (addr := ab 0 + 88#64) (m := 8) (n := 16) (by decide +kernel)]
  -- Repack SignedPreKeyRecordStructureOwn
  have hpk_pack :
      (ptsToU64 recPtr dqRec (BitVec.ofNat 64 pkCap) ∗
        ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
        ptsToU64 (recPtr + 16#64) dqRec 1569#64 ∗
        ptsTo pkPtr dqRec [8#8] ∗ ptsTo (pkPtr + 1#64) dqRec ekRaw ∗
        if dqRec = .full then
          ptsToUninit (pkPtr + 1569#64) (pkCap - 1569) ∗ MallocngBlock γ pkPtr pkCap
        else emp) ⊢
      RustVecU8Own (MallocngBlock γ) recPtr dqRec rec.publicKey := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ pkCap)
    refine Entails.trans ?_ (sepExists_intro _ pkPtr)
    simp only [hpkcap_ne, ↓reduceIte, hpk_len]
    refine pure_sepConj_intro_left ⟨hpk24, by rw [← hpk_len]; exact hpk_le_cap, hpkcap63, hpk_ne, hpk_bnd⟩ ?_
    rw [hpk_cons]; sep_cancel
  have hsig_pack :
      (ptsToU64 (recPtr + 48#64) dqRec (BitVec.ofNat 64 sigCap) ∗
        ptsToU64 (recPtr + 56#64) dqRec sigPtr ∗
        ptsToU64 (recPtr + 64#64) dqRec 64#64 ∗
        ptsTo sigPtr dqRec rec.signature ∗
        if dqRec = .full then
          ptsToUninit (sigPtr + 64#64) (sigCap - 64) ∗ MallocngBlock γ sigPtr sigCap
        else emp) ⊢
      RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec rec.signature := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ sigCap)
    refine Entails.trans ?_ (sepExists_intro _ sigPtr)
    simp only [hsigcap_ne, ↓reduceIte, hsig_len, BitVec.add_assoc,
      show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl,
      show (48#64 : BitVec 64) + 16#64 = 64#64 from rfl]
    exact pure_sepConj_intro_left ⟨hsig24, by rw [← hsig_len]; exact hsig_le_cap, hsigcap63, hsig_ne, hsig_bnd⟩
      (by sep_cancel)
  have hrec_pack :
      (RustVecU8Own (MallocngBlock γ) recPtr dqRec rec.publicKey ∗
        RustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec rec.privateKey ∗
        RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec rec.signature ∗
        ptsToU64 (recPtr + 72#64) dqRec rec.timestamp ∗
        ptsToU32 (recPtr + 80#64) dqRec rec.id ∗
        ptsTo (recPtr + 84#64) dqRec pad4) ⊢
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec := by
    dsimp only [SignedPreKeyRecordStructureOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    exact pure_sepConj_intro_left ⟨hrec88, hpad4_len⟩ Entails.rfl
  sep_rw [Entails.of_eq hrec40]; sep_rw [Entails.of_eq hrec64]; sep_rw [Entails.of_eq hab_rec88]
  sep_rw [hpk_pack]; sep_rw [hsig_pack]; sep_rw [hrec_pack]
  have htail := pubKyber_wp_tail_ok (onExit := onExit) ab sretPtr pubDirPtr pathPtr subdirPtr pathLen dqSub
    changed subdirBytes (le32 rec.id ++ rec.publicKey ++ rec.signature) sretPad40 rec.id
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 rp4 rs4
    (SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec)
    rfl rfl hDecimal hPath hDirPut hDealloc hab112 hsret48 hsretPad40 hsub_bnd hsub64 hch256 hphys hslots
  refine Entails.trans ?_ htail
  exact pure_sepConj_intro_left hab112 (by sep_cancel)

private theorem cli_pub_kyber_pre_key_deser_atom_impl
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hklen : AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec)
    (sretPtr pubDirPtr pathPtr subdirPtr recPtr : BitVec 64) (pathLen : Nat)
    (dqSub dqRec : Dfrac) (changed : List (List (BitVec 8) × List (BitVec 8)))
    (subdirBytes : List (BitVec 8)) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliPublicFilesKyberPreKeyAtom.id) ctx
      (cliPublicFilesKyberPreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr subdirPtr recPtr
        pathLen dqSub dqRec changed subdirBytes rec
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliPublicFilesKyberPreKeyAtom pl :=
    Entails.trans hctxK (by unfold CliKeygenLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxS (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  let rp3 := remPhys - poolAllocPhys 1568 - poolAllocPhys 1569 - poolAllocPhys 64
  let rs3 := remSlots6400 - poolAllocSlots6400 1568 - poolAllocSlots6400 1569 - poolAllocSlots6400 64
  let rp4 := rp3 - poolAllocPhys 1637
  let rs4 := rs3 - poolAllocSlots6400 1637
  let rp5 := rp4 - DECIMAL_POOL_PHYS
  let rs5 := rs4 - DECIMAL_POOL_SLOTS6400
  let decBs := decimalBytes rec.id.toNat
  let rp6 := rp5 - pathPoolPhys subdirBytes.length decBs.length
  let rs6 := rs5 - pathPoolSlots6400 subdirBytes.length decBs.length
  let fileVal := le32 rec.id ++ rec.publicKey ++ rec.signature
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliPublicFilesKyberPreKeyAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_noVeneers (hplK.no_veneers cliPublicFilesKyberPreKeyAtom.id))
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplR hrt
  have hmemcpy : ∀ (p : Dfrac × List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec p.1 p.2) :=
    fun p => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok p.1 p.2 hplR.sym_memcpy)
  have hExt0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
    (pubKyberSymAddr pl) cliKeygenPubKyber_ccTable pubKyberStackOf
  have hExt1 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Dfrac × List (BitVec 8))
    (sym := 3) (ccId := 4) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p => memcpyUninitSpec p.1 p.2)
    (preFn := fun p => memcpyUninitPre p.1 p.2) (postFn := fun p => memcpyUninitPost p.1 p.2)
    hExt0 (by rfl) (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa [Arm64EnvCtx.empty, pubKyberSymAddr, cliKeygenPubKyber_hints] using hmemcpy p)
  have hExt2 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Nat × Nat × Nat)
    (sym := 2) (ccId := 3) (nArgs := 2) (nRets := 1)
    (abiSpec := fun p => LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a.rdlAllocDeserReqSpec
      γ pl gid0 ma0 m0 paFloor saFloor p.1 p.2.1 p.2.2)
    (preFn := fun p => rdlAllocDeserPre γ pl gid0 ma0 m0 paFloor saFloor p.1 p.2.1 p.2.2)
    (postFn := fun p => rdlAllocDeserPost γ pl gid0 ma0 m0 paFloor saFloor p.1 p.2.1 p.2.2)
    hExt1 (by rfl) (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by
      simpa [Arm64EnvCtx.empty, Arm64EnvCtx.withCallFam_symAddr, pubKyberSymAddr,
        cliKeygenPubKyber_hints, rustAllocSym] using
        pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor p.1 p.2.1 p.2.2)
  have hExt3 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
    (sym := 5) (ccId := 4) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p => sliceConcat3NzDeserSpec γ pl p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
      .full .full .full .full (le32 rec.id) rec.publicKey rec.signature
      gid0 ma0 m0 paFloor saFloor rp3 rs3)
    (preFn := sliceConcat3CallPre γ pl (le32 rec.id) rec.publicKey rec.signature
      gid0 ma0 m0 paFloor saFloor rp3 rs3)
    (postFn := sliceConcat3CallPost γ pl (le32 rec.id) rec.publicKey rec.signature
      gid0 ma0 m0 paFloor saFloor rp3 rs3)
    hExt2 (by rfl) (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by
      simp [Arm64EnvCtx.empty, Arm64EnvCtx.withCallFam_symAddr, pubKyberSymAddr,
        cliKeygenPubKyber_hints]
      exact slice_concat3_nz_deser_ok hplR hplK hctxS hrt pool
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 .full .full .full .full
        (le32 rec.id) rec.publicKey rec.signature gid0 ma0 m0 paFloor saFloor rp3 rs3)
  have hExt4 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := BitVec 64 × Nat × Nat × Nat)
    (sym := 6) (ccId := 6) (nArgs := 3) (nRets := 0)
    (abiSpec := fun p => LibsignalBinary.Proofs.Cli.KeygenPoolDefs.rustDeallocDeserSpec
      γ pl p.1 p.2.1 gid0 ma0 m0 paFloor saFloor p.2.2.1 p.2.2.2)
    (preFn := rustDeallocDeserPre γ pl gid0 ma0 m0 paFloor saFloor)
    (postFn := rustDeallocDeserPost γ pl gid0 ma0 m0 paFloor saFloor)
    hExt3 (by rfl) (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by
      simpa [Arm64EnvCtx.empty, Arm64EnvCtx.withCallFam_symAddr, pubKyberSymAddr,
        cliKeygenPubKyber_hints, rustDeallocSym] using
        pool.rust_dealloc_ok p.1 p.2.1 gid0 ma0 m0 paFloor saFloor p.2.2.1 p.2.2.2)
  have hExt5 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := BitVec 64)
    (sym := 7) (ccId := 7) (nArgs := 2) (nRets := 0)
    (abiSpec := fun s => LibsignalBinary.Proofs.Cli.KeygenPoolDefs.decimalDeserSpec
      γ pl s rec.id gid0 ma0 m0 paFloor saFloor rp4 rs4)
    (preFn := decimalDeserPre γ pl rec.id gid0 ma0 m0 paFloor saFloor rp4 rs4)
    (postFn := decimalDeserPost γ pl rec.id gid0 ma0 m0 paFloor saFloor rp4 rs4)
    hExt4 (by rfl) (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun s => by
      simp [Arm64EnvCtx.empty, Arm64EnvCtx.withCallFam_symAddr, pubKyberSymAddr,
        cliKeygenPubKyber_hints]
      exact pool.decimal_ok s rec.id gid0 ma0 m0 paFloor saFloor rp4 rs4)
  have hExt6 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := BitVec 64 × BitVec 64)
    (sym := 8) (ccId := 8) (nArgs := 5) (nRets := 0)
    (abiSpec := fun p => LibsignalBinary.Proofs.Cli.KeygenPoolDefs.pathDeserSpec
      γ pl p.1 subdirPtr p.2 dqSub .full subdirBytes decBs gid0 ma0 m0 paFloor saFloor rp5 rs5)
    (preFn := pathDeserPre γ pl subdirPtr dqSub subdirBytes decBs gid0 ma0 m0 paFloor saFloor rp5 rs5)
    (postFn := pathDeserPost γ pl subdirPtr dqSub subdirBytes decBs gid0 ma0 m0 paFloor saFloor rp5 rs5)
    hExt5 (by rfl) (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by
      simp [Arm64EnvCtx.empty, Arm64EnvCtx.withCallFam_symAddr, pubKyberSymAddr,
        cliKeygenPubKyber_hints]
      exact pool.path_ok p.1 subdirPtr p.2 dqSub .full subdirBytes decBs
        gid0 ma0 m0 paFloor saFloor rp5 rs5)
  have hExt7 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := BitVec 64 × BitVec 64)
    (sym := 9) (ccId := 6) (nArgs := 3) (nRets := 0)
    (abiSpec := fun p => LibsignalBinary.Proofs.Cli.KeygenPoolDefs.dirPutStringDeserSpec
      γ pl pubDirPtr pathPtr p.1 p.2 pathLen changed (pathBytes subdirBytes decBs) fileVal
      gid0 ma0 m0 paFloor saFloor rp6 rs6)
    (preFn := dirPutStringDeserPre γ pl pubDirPtr pathPtr pathLen changed
      (pathBytes subdirBytes decBs) fileVal gid0 ma0 m0 paFloor saFloor rp6 rs6)
    (postFn := dirPutStringDeserPost γ pl pubDirPtr pathPtr pathLen changed
      (pathBytes subdirBytes decBs) fileVal gid0 ma0 m0 paFloor saFloor rp6 rs6)
    hExt6 (by rfl) (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by
      simp [Arm64EnvCtx.empty, Arm64EnvCtx.withCallFam_symAddr, pubKyberSymAddr,
        cliKeygenPubKyber_hints]
      exact pool.dir_put_string_ok pubDirPtr pathPtr p.1 p.2 pathLen changed
        (pathBytes subdirBytes decBs) fileVal gid0 ma0 m0 paFloor saFloor rp6 rs6)
  have hExt8 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 0) (nRets := 0)
    (abiSpec := rustNoAllocShimSpec)
    (preFn := fun _ => emp) (postFn := fun _ _ => emp) hExt7 (by rfl) (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (by simpa [Arm64EnvCtx.empty, Arm64EnvCtx.withCallFam_symAddr, pubKyberSymAddr,
          cliKeygenPubKyber_hints, rustNoAllocShimSym] using hshim)
  have hExt : ProofLib.Arm64.V5.Arm64ExtSound onExit ctx
      (pubKyberExt γ pl pubDirPtr pathPtr subdirPtr pathLen dqSub changed subdirBytes rec
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      pubKyberStackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 0) (nRets := 1)
      (abiSpec := kemPublicKeyLengthSpec)
      (preFn := fun _ => emp) (postFn := kemPubKeyLenPost) hExt8 (by rfl) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (by simpa [Arm64EnvCtx.empty, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
            pubKyberSymAddr, cliKeygenPubKyber_hints, kemPublicKeyLengthSym] using hklen)
  have hLinked : Arm64ProgLinked onExit ctx pubKyberProg
      (pubKyberExt γ pl pubDirPtr pathPtr subdirPtr pathLen dqSub changed subdirBytes rec
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      pubKyberStackOf .sysv :=
    (arm64ProgLinked_empty hExt).add (P := MidProg.empty) (sym := 13)
      (mf := { fn := cliKeygenPubKyber_l2, cc := 0, abPred := pubKyberAbPred })
      (by rfl) fun envCtx hSym _ _ hCalls => by
        refine cliKeygenPubKyber_lowerSoundWith onExit pl ctx envCtx (960 + 4960)
          (fun d => pubKyberStackOf d.sym) hcode hven
          (fun d hd => by
            simp only [cliKeygenPubKyber_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              decide +kernel)
          (fun desc calleeCc sig spec hMem hLk hSig hCall => ?_)
          (fun desc hMem => by
            rw [hSym]; simp only [pubKyberExt, Arm64EnvCtx.withCallFam_symAddr,
              Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty]
            simp only [cliKeygenPubKyber_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl; rfl)
        simp only [cliKeygenPubKyber_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, by
            have hRes := hCalls _ _ calleeCc sig spec hLk hSig hCall
            simpa [pubKyberExt, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr,
              Arm64EnvCtx.empty, pubKyberSymAddr, cliKeygenPubKyber_hints] using hRes⟩
  let ext := pubKyberExt γ pl pubDirPtr pathPtr subdirPtr pathLen dqSub changed subdirBytes rec
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  have hKlenExt : ext.calls 0 1
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 0 1 (fun _ => emp) kemPubKeyLenPost) :=
    Or.inl ⟨rfl, rfl, rfl⟩
  have hShimExt : ext.calls 1 2
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)) :=
    Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hDirPutExt : ∀ p, ext.calls 9 6
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 6 3 0
        (dirPutStringDeserPre γ pl pubDirPtr pathPtr pathLen changed
          (pathBytes subdirBytes decBs) fileVal gid0 ma0 m0 paFloor saFloor rp6 rs6 p)
        (dirPutStringDeserPost γ pl pubDirPtr pathPtr pathLen changed
          (pathBytes subdirBytes decBs) fileVal gid0 ma0 m0 paFloor saFloor rp6 rs6 p)) := fun p =>
    Or.inr (Or.inr (Arm64EnvCtx.withCallFam_self _ _ _ _ p))
  have hPathExt : ∀ p, ext.calls 8 8
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 8 5 0
        (pathDeserPre γ pl subdirPtr dqSub subdirBytes decBs gid0 ma0 m0 paFloor saFloor rp5 rs5 p)
        (pathDeserPost γ pl subdirPtr dqSub subdirBytes decBs gid0 ma0 m0 paFloor saFloor rp5 rs5 p)) := fun p =>
    Or.inr (Or.inr (Or.inr (Arm64EnvCtx.withCallFam_self _ _ _ _ p)))
  have hDecimalExt : ∀ s, ext.calls 7 7
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 7 2 0
        (decimalDeserPre γ pl rec.id gid0 ma0 m0 paFloor saFloor rp4 rs4 s)
        (decimalDeserPost γ pl rec.id gid0 ma0 m0 paFloor saFloor rp4 rs4 s)) := fun s =>
    Or.inr (Or.inr (Or.inr (Or.inr (Arm64EnvCtx.withCallFam_self _ _ _ _ s))))
  have hDeallocExt : ∀ p, ext.calls 6 6
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 6 3 0
        (rustDeallocDeserPre γ pl gid0 ma0 m0 paFloor saFloor p)
        (rustDeallocDeserPost γ pl gid0 ma0 m0 paFloor saFloor p)) := fun p =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Arm64EnvCtx.withCallFam_self _ _ _ _ p)))))
  have hConcat3Ext : ∀ p, ext.calls 5 4
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 1
        (sliceConcat3CallPre γ pl (le32 rec.id) rec.publicKey rec.signature
          gid0 ma0 m0 paFloor saFloor rp3 rs3 p)
        (sliceConcat3CallPost γ pl (le32 rec.id) rec.publicKey rec.signature
          gid0 ma0 m0 paFloor saFloor rp3 rs3 p)) := fun p =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Arm64EnvCtx.withCallFam_self _ _ _ _ p))))))
  have hAllocExt : ∀ p : Nat × Nat × Nat, ext.calls 2 3
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 2 1
        (rdlAllocDeserPre γ pl gid0 ma0 m0 paFloor saFloor p.1 p.2.1 p.2.2)
        (rdlAllocDeserPost γ pl gid0 ma0 m0 paFloor saFloor p.1 p.2.1 p.2.2)) := fun p =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Arm64EnvCtx.withCallFam_self _ _ _ _ p)))))))
  have hMcExt : ∀ p : Dfrac × List (BitVec 8), ext.calls 3 4
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 1
        (memcpyUninitPre p.1 p.2) (memcpyUninitPost p.1 p.2)) := fun p =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Arm64EnvCtx.withCallFam_self _ _ _ _ p))))))))
  have hRes := abiCallOk_of_wpProgCall_sret_first
    (abiSpec := cliPublicFilesKyberPreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr subdirPtr recPtr
      pathLen dqSub dqRec changed subdirBytes rec
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (nArgs := 5) (sym := 13) (ccId := 0) (cc := cliKeygenPubKyber_cc) (tp := 0#64)
    hLinked (by rfl) (by change 208 + (960 + 4960) ≤ 1400 + 4960; omega)
    (fun _ xs => match xs with
      | [x0, x1, x2, x3, x4] =>
          ⌜x0 = sretPtr ∧ x1 = pubDirPtr ∧ x2 = subdirPtr ∧
            x3 = BitVec.ofNat 64 subdirBytes.length ∧ x4 = recPtr ∧
            sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ subdirPtr.toNat + subdirBytes.length ≤ 2 ^ 64 ∧
            subdirBytes.length ≤ 64 ∧ changed.length ≤ 256 ∧
            (∃ ekRaw : List (BitVec 8), rec.publicKey = 8#8 :: ekRaw ∧ ekRaw.length = 1568) ∧
            rec.signature.length = 64 ∧
            pubKyberPoolPhys subdirBytes.length changed.length ≤ remPhys ∧
            pubKyberPoolSlots6400 subdirBytes.length changed.length ≤ remSlots6400⌝ ∗
          ptsToUninit sretPtr 48 ∗
          DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full changed ∗
          ptsTo subdirPtr dqSub subdirBytes ∗
          SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      | _ => ⌜False⌝)
    (fun _ _ =>
      ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) ∗
      DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full
        (LibsignalBinary.Proofs.Cli.StoresDefs.dirUpsert changed
          (pathBytes subdirBytes (decimalBytes rec.id.toNat))
          (le32 rec.id ++ rec.publicKey ++ rec.signature)) ∗
      ptsTo subdirPtr dqSub subdirBytes ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - pubKyberPoolPhys subdirBytes.length changed.length)
        (remSlots6400 - pubKyberPoolSlots6400 subdirBytes.length changed.length))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun x8 xs hLen => by
      match xs, hLen with
      | [x0, x1, x2, x3, x4], _ =>
          refine Entails.trans (AtomSep.sepConj_elim_right ctx _) ?_
          refine pure_sepConj_elim_left fun
            ⟨hx0, hx1, hx2, hx3, hx4, hsret48, hsub_bnd, hsub64, hch256,
              ⟨ekRaw, hpk_eq, hek_len⟩, hsig_len, hphys, hslots⟩ => ?_
          subst hx0 hx1 hx2 hx3 hx4
          exact pubKyber_wp_ok x8 x0 x1 pathPtr x2 x4 pathLen dqSub dqRec
            changed subdirBytes rec gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
            hKlenExt hShimExt
            (fun req rp rs => hAllocExt (req, rp, rs))
            (fun dq src => hMcExt (dq, src))
            (fun a b c d e => hConcat3Ext (a, b, c, d, e))
            (fun ptr req rp rs => hDeallocExt (ptr, req, rp, rs))
            hDecimalExt
            (fun a b => hPathExt (a, b))
            (fun a b => hDirPutExt (a, b))
            hsret48 hsub_bnd hsub64 hch256 ekRaw hpk_eq hek_len hsig_len hphys hslots)
    (by rfl) (by omega)
  simpa [ext, pubKyberExt, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr,
    Arm64EnvCtx.empty, pubKyberSymAddr] using hRes

/-- Pooled `PublicFiles::kyber_pre_key` atom contract on `DeserHeap0` (`C11`). -/
theorem cli_pub_kyber_pre_key_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (sretPtr pubDirPtr pathPtr subdirPtr recPtr : BitVec 64) (pathLen : Nat)
    (dqSub dqRec : Dfrac) (changed : List (List (BitVec 8) × List (BitVec 8)))
    (subdirBytes : List (BitVec 8)) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliPublicFilesKyberPreKeyAtom.id) ctx
      (cliPublicFilesKyberPreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr subdirPtr recPtr
        pathLen dqSub dqRec changed subdirBytes rec
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
  cli_pub_kyber_pre_key_deser_atom_impl hplR hplK hctxS hctxK hrt pool pool.kem_pub_key_len_ok
    sretPtr pubDirPtr pathPtr subdirPtr recPtr pathLen dqSub dqRec changed subdirBytes rec
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Symbol-addressed `PublicFiles::kyber_pre_key` contract (`0-sorry` wrapper). -/
theorem cli_pub_kyber_pre_key_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (sretPtr pubDirPtr pathPtr subdirPtr recPtr : BitVec 64) (pathLen : Nat)
    (dqSub dqRec : Dfrac) (changed : List (List (BitVec 8) × List (BitVec 8)))
    (subdirBytes : List (BitVec 8)) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr cliPublicFilesKyberPreKeySym) ctx
      (cliPublicFilesKyberPreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr subdirPtr recPtr
        pathLen dqSub dqRec changed subdirBytes rec
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_pub_kyber_pre_key]
  exact cli_pub_kyber_pre_key_deser_atom_ok hplR hplK hctxS hctxK hrt pool sretPtr pubDirPtr
    pathPtr subdirPtr recPtr pathLen dqSub dqRec changed subdirBytes rec
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- `0-sorry` assembly of `CliKeygenAtomContracts` from `C07`–`C11`. -/
theorem cli_keygen_atom_contracts_of_parts
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hvarint : ∀ val vecPtr bufPtr cap bs,
      val.toNat < 2 ^ 63 →
      AbiCallOk onExit (pl.atomAddr cliEncodeVarintAtom.id) ctx
        (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs))
    (hspkEnc : ∀ sretPtr recPtr dqRec rec gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliSpkEncodeToVecAtom.id) ctx
        (cliSpkEncodeToVecDeserSpec γ pl sretPtr recPtr dqRec rec gid0 ma0 m0 paF saF rp rs))
    (hkpkNew : ∀ sretPtr kpPtr sigPtr dqKp dqSig id ek dk sig gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliKyberPreKeyNewAtom.id) ctx
        (cliKyberPreKeyNewDeserSpec γ pl sretPtr kpPtr sigPtr dqKp dqSig id ek dk sig
          gid0 ma0 m0 paF saF rp rs))
    (hopkSave : ∀ sretPtr dirPtr pathPtr recPtr pathLen dqRec ch id recId pubB privB
      gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliOneTimePreKeyFilesSaveAtom.id) ctx
        (cliOneTimePreKeyFilesSaveDeserSpec γ pl sretPtr dirPtr pathPtr recPtr pathLen dqRec
          ch id recId pubB privB gid0 ma0 m0 paF saF rp rs))
    (hkpkOt : ∀ sretPtr kfPtr pathPtr recPtr pathLen dqRec ch id rec gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliKyberPreKeyFilesSaveOneTimeAtom.id) ctx
        (cliKyberPreKeyFilesSaveOneTimeDeserSpec γ pl sretPtr kfPtr pathPtr recPtr pathLen dqRec
          ch id rec gid0 ma0 m0 paF saF rp rs))
    (hkpkLr : ∀ sretPtr kfPtr pathPtr recPtr pathLen dqRec ch rec gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliKyberPreKeyFilesSaveLastResortAtom.id) ctx
        (cliKyberPreKeyFilesSaveLastResortDeserSpec γ pl sretPtr kfPtr pathPtr recPtr pathLen dqRec
          ch rec gid0 ma0 m0 paF saF rp rs))
    (hpubOpk : ∀ sretPtr pubDirPtr pathPtr recPtr pathLen dqRec ch pk privB id
      gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliPublicFilesOneTimePreKeyAtom.id) ctx
        (cliPublicFilesOneTimePreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr recPtr pathLen dqRec
          ch pk privB id gid0 ma0 m0 paF saF rp rs)) :
    CliKeygenAtomContracts onExit pl ctx γ where
  encode_varint_ok := hvarint
  spk_encode_to_vec_ok := hspkEnc
  kyber_pre_key_new_ok := hkpkNew
  opk_save_ok := hopkSave
  kpk_save_one_time_ok := hkpkOt
  kpk_save_last_resort_ok := hkpkLr
  pub_one_time_pre_key_ok := hpubOpk
  pub_kyber_pre_key_ok :=
    cli_pub_kyber_pre_key_deser_atom_ok hplR hplK hctxS hctxK hrt pool

end LibsignalBinary.Proofs.Cli.KeygenPublicKyber
