/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.KeygenPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5KeygenPubOpkDecomp

/-!
# Pooled `PublicFiles::one_time_pre_key` Proof (`Cli.KeygenPublicOpk`)

ProofLib V5 (`v0.92.0`) proof of `libsignal_cli::public::PublicFiles::one_time_pre_key` (`C10`)
on `DeserHeap0`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenPublicOpk

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac GName AbiSpec AbiCallOk MachineRegs CodeAtomLoaded Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left sepExists_intro sepExists_elim pers_dup)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded roDataAtomLoaded_noRelocs
  dataAtomRealizesSlice_bounds)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noVeneers)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoVerification.SignalSession (le32)
open LibsignalBinary.Generated.Cli (lanon_003f00a79e91920624d59726495b7b90_47Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes pathBytes DirOwn)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirUpsert oneTimePreKeysDirBytes BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresLoadedCtx CliStoresDataCtxPart1 publicKeySerializeSym)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (cliSliceConcatAtom)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  cliPublicFilesOneTimePreKeySym cliPublicFilesOneTimePreKeyAtom
  CliKeygenPlacement CliKeygenLoadedCtx)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  pathPoolPhys pathPoolSlots6400
  dirPutStringPoolPhys dirPutStringPoolSlots6400
  cliDecimalAtom cliPathAtom cliDirPutStringAtom
  rustDeallocDeserSpec decimalDeserSpec pathDeserSpec sliceConcat2DeserSpec dirPutStringDeserSpec
  KeygenPoolContracts)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  pubOpkPoolPhys pubOpkPoolSlots6400 cliPublicFilesOneTimePreKeyDeserSpec)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own PreKeyRecordOwn PublicKeyAt ResultNeg2Own ResultNeg2AnyErrOwn resultOkNeg2Word)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  preKeyRecordPublicKeySym
  preKeyRecordPublicKeySpec publicKeySerializeDeserSpec ProtocolKeygenContracts)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (rustDeallocSym)
open ProofLib.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5KeygenPubOpkDecomp (
  cliKeygenPubOpk_l2 cliKeygenPubOpk_hints cliKeygenPubOpk_ccTable
  cliKeygenPubOpk_lowerSoundWith)

private theorem pull_pure_2 {A B Q : SepProp} {P : Prop} (h : P → (A ∗ B) ⊢ Q) :
    (A ∗ ⌜P⌝ ∗ B) ⊢ Q :=
  Entails.trans (by sep_perm) (AtomSep.pure_sepConj_elim_left h)

private theorem pull_exists_l {α : Type _} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q := by
  ipm enter as [⟨x, hx⟩, hr]; ipm exit; exact Entails.trans (by sep_cancel) (h x)

private theorem pack_ok_unit_result (γ : GName) (sretPtr : BitVec 64)
    (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64) (pad : List (BitVec 8)) (hpad : pad.length = 40) :
    (ptsTo sretPtr .full (AsmCore.leBytes64 resultOkNeg2Word) ∗ ptsTo (sretPtr + 8#64) .full pad) ⊢
      ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) := by
  unfold ResultNeg2AnyErrOwn
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hsret, by decide +kernel, hpad⟩ ?_
  change _ ⊢ (ptsToU64 sretPtr .full resultOkNeg2Word ∗ emp ∗ ptsTo (sretPtr + 8#64) .full pad)
  sep_perm

private theorem growReq_le_pow30 {n : Nat} (hn : n ≤ 256) :
    48 * rawVecGrowOneCap n ≤ 2 ^ 30 := by
  unfold rawVecGrowOneCap; simp only [Nat.max_def]; split <;> omega

private theorem publicKey_serialize_length (pk : PublicKey) : pk.serialize.length = 33 := by
  simp [PublicKey.serialize]

private theorem publicKey_deserialize_serialize (pk : PublicKey) :
    PublicKey.deserialize pk.serialize = .ok pk := by
  rcases pk with ⟨⟨bs, hbs⟩⟩
  simp [PublicKey.deserialize, PublicKey.serialize, hbs, List.take_of_length_le]

private theorem leBytes32_eq_le32 (v : BitVec 32) : AsmCore.leBytes32 v = le32 v := by
  simp only [AsmCore.leBytes32, le32]

private theorem pathPool_17_le {n : Nat} (hn : n ≤ 10) :
    pathPoolPhys oneTimePreKeysDirBytes.length n ≤
      pathPoolPhys oneTimePreKeysDirBytes.length 10 ∧
    pathPoolSlots6400 oneTimePreKeysDirBytes.length n ≤
      pathPoolSlots6400 oneTimePreKeysDirBytes.length 10 := by
  have hall : ∀ k : Fin 11,
      pathPoolPhys oneTimePreKeysDirBytes.length k.1 ≤
        pathPoolPhys oneTimePreKeysDirBytes.length 10 ∧
      pathPoolSlots6400 oneTimePreKeysDirBytes.length k.1 ≤
        pathPoolSlots6400 oneTimePreKeysDirBytes.length 10 := by
    decide +kernel
  exact hall ⟨n, by omega⟩

private theorem oneTimePreKeysDirAtom_bytes_eq :
    lanon_003f00a79e91920624d59726495b7b90_47Atom.bytes = oneTimePreKeysDirBytes := by
  decide +kernel

private theorem oneTimePreKeysDirAtom_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_47Atom pl ⊢
      ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id).toNat +
          oneTimePreKeysDirBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) .discarded
        oneTimePreKeysDirBytes := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) ?_
  refine sepConj_mono ?_ ?_
  · unfold RODataAtomLoaded
    apply sepExists_elim; intro slice
    apply AtomSep.pure_sepConj_elim_left; intro hreal
    have hb := (dataAtomRealizesSlice_bounds hreal).2.2
    have hsz : lanon_003f00a79e91920624d59726495b7b90_47Atom.size =
        oneTimePreKeysDirBytes.length := by decide +kernel
    have h64 : (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id).toNat +
        oneTimePreKeysDirBytes.length ≤ 2 ^ 64 := by omega
    exact Entails.trans (by sep_cancel : ptsTo _ .discarded slice ⊢ emp)
      (by simpa using pure_sepConj_intro_left h64 (Entails.rfl (P := emp)))
  · rw [← oneTimePreKeysDirAtom_bytes_eq]
    exact roDataAtomLoaded_noRelocs (hnorel := rfl) (hlen := by decide +kernel)

private theorem leBytes128_word128OfBytesLE {bs : List (BitVec 8)} (hlen : bs.length = 16) :
    AsmCore.leBytes128 (AsmCore.word128OfBytesLE bs 0) = bs :=
  Val.encodeLE_decodeLE .w128 hlen

private theorem split_pk_u128 (addr : BitVec 64) (dq : Dfrac) (pk : PublicKey) :
    ptsTo addr dq pk.bytes.toList =
      (AtomSep.ptsToU128 addr dq (AsmCore.word128OfBytesLE (pk.bytes.toList.take 16) 0) ∗
       AtomSep.ptsToU128 (addr + 16#64) dq (AsmCore.word128OfBytesLE (pk.bytes.toList.drop 16) 0)) := by
  have h16 : (pk.bytes.toList.take 16).length = 16 := by simp
  have h16' : (pk.bytes.toList.drop 16).length = 16 := by simp
  change _ = (ptsTo addr dq (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (pk.bytes.toList.take 16) 0)) ∗
    ptsTo (addr + 16#64) dq (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (pk.bytes.toList.drop 16) 0)))
  rw [leBytes128_word128OfBytesLE h16, leBytes128_word128OfBytesLE h16']
  conv_lhs => rw [← List.take_append_drop 16 pk.bytes.toList]
  rw [AtomSep.ptsTo_append (by simp), h16]

private theorem unpack_preKeyRecord (γ : GName) (ptr : BitVec 64) (dq : Dfrac)
    (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32) :
    PreKeyRecordOwn (MallocngBlock γ) ptr dq pubBytes privBytes preKeyId ⊢
      ∃ₛ pad : List (BitVec 8),
        ⌜ptr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        RustVecU8Own (MallocngBlock γ) ptr dq pubBytes ∗
        RustVecU8Own (MallocngBlock γ) (ptr + 24#64) dq privBytes ∗
        ptsToU32 (ptr + 48#64) dq preKeyId ∗
        ptsTo (ptr + 52#64) dq pad := by
  unfold PreKeyRecordOwn; exact Entails.rfl

private theorem unpack_res_pk (γ : GName) (sretPtr : BitVec 64) (pk : PublicKey) :
    ResultNeg2Own (MallocngBlock γ) 32 PublicKeyAt sretPtr .full (.ok pk) ⊢
      ∃ₛ pad : List (BitVec 8),
        ⌜pad.length = 8⌝ ∗
        ptsToU64 sretPtr .full resultOkNeg2Word ∗
        AtomSep.ptsToU128 (sretPtr + 8#64) .full (AsmCore.word128OfBytesLE (pk.bytes.toList.take 16) 0) ∗
        AtomSep.ptsToU128 (sretPtr + 24#64) .full (AsmCore.word128OfBytesLE (pk.bytes.toList.drop 16) 0) ∗
        ptsTo (sretPtr + 40#64) .full pad := by
  unfold ResultNeg2Own PublicKeyAt
  apply sepExists_elim; intro pad
  apply AtomSep.pure_sepConj_elim_left; intro ⟨_, _, hpad⟩
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine Entails.trans (by sep_perm :
    (ptsToU64 sretPtr .full resultOkNeg2Word ∗
      (⌜(sretPtr + 8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (sretPtr + 8#64) .full pk.bytes.toList) ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (8 + 32)) .full pad) ⊢
    ⌜(sretPtr + 8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
      (ptsToU64 sretPtr .full resultOkNeg2Word ∗ ptsTo (sretPtr + 8#64) .full pk.bytes.toList ∗
       ptsTo (sretPtr + BitVec.ofNat 64 (8 + 32)) .full pad)) ?_
  apply AtomSep.pure_sepConj_elim_left; intro _
  refine pure_sepConj_intro_left hpad ?_
  rw [split_pk_u128 (sretPtr + 8#64) .full pk]
  have h24 : (sretPtr + 8#64) + 16#64 = sretPtr + 24#64 := by bv_omega
  have h40 : sretPtr + BitVec.ofNat 64 (8 + 32) = sretPtr + 40#64 := by bv_omega
  rw [h24, h40]
  sep_cancel

private theorem unpack_box_slice_33 (γ : GName) (ptr len : BitVec 64) (pk : PublicKey) :
    BoxSliceRegsOwn (MallocngBlock γ) ptr len pk.serialize ⊢
      ⌜ptr ≠ 0#64 ∧ ptr.toNat + 33 ≤ 2 ^ 64 ∧ len = 33#64⌝ ∗
      ptsTo ptr .full pk.serialize ∗ MallocngBlock γ ptr 33 := by
  unfold BoxSliceRegsOwn
  apply AtomSep.pure_sepConj_elim_left; intro ⟨_, hne, hbnd, hlen⟩
  have h33 : pk.serialize.length = 33 := publicKey_serialize_length pk
  rw [h33] at hbnd hlen ⊢
  simp only [show (33 : Nat) ≠ 0 by omega, ↓reduceIte]
  refine pure_sepConj_intro_left ⟨hne, hbnd, hlen⟩ ?_
  exact Entails.rfl

private theorem unpack_dec_vec (γ : GName) (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (hpos : 1 ≤ bs.length) :
    RustVecU8Own (MallocngBlock γ) hdrPtr .full bs ⊢
      ∃ₛ (bufPtr : BitVec 64) (cap : Nat),
        ⌜1 ≤ cap ∧ cap < 2 ^ 63 ∧ bs.length ≤ cap ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        MallocngBlock γ bufPtr cap := by
  unfold RustVecU8Own
  apply sepExists_elim; intro cap
  apply sepExists_elim; intro bufPtr
  apply AtomSep.pure_sepConj_elim_left; intro ⟨_, hle, hcap63, hne, hbnd⟩
  have h1 : 1 ≤ cap := by omega
  simp only [show cap ≠ 0 by omega, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine pure_sepConj_intro_left ⟨h1, hcap63, hle, hne, hbnd⟩ ?_
  sep_cancel

private theorem bupd_ptsTo_to_uninit (a : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a bs.length :=
  ProofLib.V4.Tactics.bupd_reclaim_ptsTo (L := AtomSep.IPM.instIpmLogicAtomSep) a bs

private theorem bupd_reclaim_in_wpOps {P_ : MidProg} {ext : arm64V4Arch.EnvCtx}
    {cfg : arm64V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ops : List Op} {env : List Val} {k : List Val → SepProp}
    {P P' F : SepProp}
    [hElim : @AtomSep.IPM.ElimBupd SepProp AtomSep.IPM.instIpmLogicAtomSep
      (wpOps (progArch arm64V4Arch .erased P_ ext cfg onExit) .erased ext cfg ab onExit ops env k)]
    (hBupd : P ⊢ |==> P')
    (hCont : (P' ∗ F) ⊢ wpOps (progArch arm64V4Arch .erased P_ ext cfg onExit) .erased ext cfg ab onExit ops env k) :
    (P ∗ F) ⊢ wpOps (progArch arm64V4Arch .erased P_ ext cfg onExit) .erased ext cfg ab onExit ops env k := by
  refine Entails.trans (sepConj_mono hBupd Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r P' F) ?_
  refine Entails.trans (AtomSep.bupd_mono hCont) ?_
  exact hElim.elim_bupd

private theorem extDecimalBytes_length_pos (n : Nat) : 1 ≤ (decimalBytes n).length := by
  unfold decimalBytes
  split
  · simp
  · simp

private theorem extDecimalBytes_length_le_pow10 :
    ∀ (k n : Nat), n < 10 ^ (k + 1) → (decimalBytes n).length ≤ k + 1
  | 0, n, hlt => by
      unfold decimalBytes
      split
      · simp
      · omega
  | k + 1, n, hlt => by
      unfold decimalBytes
      split
      · simp
      · rw [List.length_append]
        have hdiv : n / 10 < 10 ^ (k + 1) := by
          have : 10 ^ (k + 1 + 1) = 10 ^ (k + 1) * 10 := Nat.pow_succ _ _
          omega
        have ih := extDecimalBytes_length_le_pow10 k (n / 10) hdiv
        simp; omega

private theorem extDecimalBytes_u32_le_ten {n : Nat} (h : n < 2 ^ 32) :
    (decimalBytes n).length ≤ 10 :=
  extDecimalBytes_length_le_pow10 9 n (by omega)

private theorem abiCallOk_of_pre_false {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} (hFalse : ∀ rb, spec.pre rb ⊢ ⌜False⌝) :
    AbiCallOk onExit entry ctx spec := by
  intro rb cap _ _
  refine AtomSep.Reaches.mono_pre ?_ (AtomSep.Reaches.false_left onExit entry _)
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (hFalse rb)))) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) ?_
  exact AtomSep.pure_sepConj_elim_left False.elim

/-- Blocks 3–5 of `PublicFiles::one_time_pre_key` (`decimal`, `path`, `dir_put_string`,
`rust_dealloc`, return `Ok(())`). Kept opaque in `ext`/`prog` for fast checking. -/
private theorem pub_opk_blk3
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {γ : GName}
    {prog : MidProg} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64}
    {sretPtr pubDirPtr pathPtr recPtr roAddr pkSerPtr : BitVec 64}
    {pathLen : Nat} {dqRec : Dfrac}
    {changed : List (List (BitVec 8) × List (BitVec 8))}
    {pk : PublicKey} {privBytes pad40 padRes : List (BitVec 8)}
    {preKeyId : BitVec 32}
    {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remP2 remS2 remP3 remS3 remP4 remS4 remP5 remS5 : Nat}
    (hFns3 : prog.fns 3 = none)
    (hFns4 : prog.fns 4 = none)
    (hFns6 : prog.fns 6 = none)
    (hFns7 : prog.fns 7 = none)
    (hSa5 : (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)).symAddr ext 5 = roAddr)
    (hAb0 : (ab 0).toNat + 176 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hRoBnd : roAddr.toNat + oneTimePreKeysDirBytes.length ≤ 2 ^ 64)
    (hpad40 : pad40.length = 40)
    (hPadRes : padRes.length = 8)
    (hDecPos : 1 ≤ (decimalBytes preKeyId.toNat).length)
    (hHeapLeP : remPhys - pubOpkPoolPhys changed.length ≤ remP5)
    (hHeapLeS : remSlots6400 - pubOpkPoolSlots6400 changed.length ≤ remS5)
    (hCall3 : ∀ (p : BitVec 64 × Nat × Nat × Nat),
      ext.calls 3 4 (mkV4GprSpec 4 3 0
        (fun xs => match xs with
          | [x0, _, _] =>
            ⌜x0 = p.1 ∧ p.1 ≠ 0#64⌝ ∗
            ptsToUninit p.1 p.2.1 ∗ MallocngBlock γ p.1 p.2.1 ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor p.2.2.1 p.2.2.2
          | _ => ⌜False⌝)
        (fun _ _ => emp ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor p.2.2.1 p.2.2.2)))
    (hCall4 : ∀ (dst : BitVec 64),
      ext.calls 4 5 (mkV4GprSpec 5 2 0
        (fun xs => match xs with
          | [x0, x1] =>
            ⌜x0 = dst ∧ x1 = BitVec.zeroExtend 64 preKeyId ∧ dst.toNat + 24 ≤ 2 ^ 64⌝ ∗
            ptsToUninit dst 24 ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP2 remS2
          | _ => ⌜False⌝)
        (fun _ _ =>
          RustVecU8Own (MallocngBlock γ) dst .full (decimalBytes preKeyId.toNat) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP3 remS3)))
    (hCall6 : ∀ (p : BitVec 64 × BitVec 64),
      ext.calls 6 6 (mkV4GprSpec 6 5 0
        (fun xs => match xs with
          | [x0, x1, x2, x3, x4] =>
            ⌜x0 = p.1 ∧ x1 = roAddr ∧ x2 = 17#64 ∧
              x3 = p.2 ∧ x4 = BitVec.ofNat 64 (decimalBytes preKeyId.toNat).length ∧
              p.1.toNat + 24 ≤ 2 ^ 64 ∧
              roAddr.toNat + oneTimePreKeysDirBytes.length ≤ 2 ^ 64 ∧
              p.2.toNat + (decimalBytes preKeyId.toNat).length ≤ 2 ^ 64⌝ ∗
            ptsToUninit p.1 24 ∗
            ptsTo roAddr .discarded oneTimePreKeysDirBytes ∗
            ptsTo p.2 .full (decimalBytes preKeyId.toNat) ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP3 remS3
          | _ => ⌜False⌝)
        (fun _ _ =>
          RustVecU8Own (MallocngBlock γ) p.1 .full
            (pathBytes oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat)) ∗
          ptsTo roAddr .discarded oneTimePreKeysDirBytes ∗
          ptsTo p.2 .full (decimalBytes preKeyId.toNat) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP4 remS4)))
    (hCall7 : ∀ (p : BitVec 64 × BitVec 64),
      ext.calls 7 4 (mkV4GprSpec 4 3 0
        (fun xs => match xs with
          | [x0, x1, x2] =>
            ⌜x0 = pubDirPtr ∧ x1 = p.1 ∧ x2 = p.2⌝ ∗
            DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full changed ∗
            RustVecU8Own (MallocngBlock γ) p.1 .full
              (pathBytes oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat)) ∗
            RustVecU8Own (MallocngBlock γ) p.2 .full (le32 preKeyId ++ pk.serialize) ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP4 remS4
          | _ => ⌜False⌝)
        (fun _ _ =>
          DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full
            (dirUpsert changed (pathBytes oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat))
              (le32 preKeyId ++ pk.serialize)) ∗
          ptsToUninit p.1 24 ∗ ptsToUninit p.2 24 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP5 remS5))) :
    let post : List Val → SepProp := fun rets =>
      |==>
        (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenPubOpk_l2.allocas ab ∗
          matchGprList 0 rets fun _ =>
            ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) ∗
            DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full
              (dirUpsert changed (pathBytes oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat))
                (le32 preKeyId ++ pk.serialize)) ∗
            PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pk.serialize privBytes preKeyId ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
              (remPhys - pubOpkPoolPhys changed.length)
              (remSlots6400 - pubOpkPoolSlots6400 changed.length))
    (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP2 remS2 ∗
     RustVecU8Own (MallocngBlock γ) (ab 0) .full (le32 preKeyId ++ pk.serialize) ∗
     ptsToU64 (ab 0 + 24#64) .full (ab 0 + 60#64) ∗
     ptsToU64 (ab 0 + 32#64) .full 4#64 ∗
     ptsToU64 (ab 0 + 40#64) .full pkSerPtr ∗
     ptsToU64 (ab 0 + 48#64) .full 33#64 ∗
     ptsToUninit (ab 0 + 56#64) 4 ∗
     ptsTo (ab 0 + 60#64) .full (le32 preKeyId) ∗
     PublicKeyAt (ab 0 + 64#64) .full pk ∗
     ptsTo (ab 0 + 96#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (pk.bytes.toList.take 16) 0)) ∗
     ptsTo (ab 0 + 112#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (pk.bytes.toList.drop 16) 0)) ∗
     ptsToU64 (ab 0 + 128#64) .full resultOkNeg2Word ∗
     AtomSep.ptsToU128 (ab 0 + 136#64) .full (AsmCore.word128OfBytesLE (pk.bytes.toList.take 16) 0) ∗
     AtomSep.ptsToU128 (ab 0 + 152#64) .full (AsmCore.word128OfBytesLE (pk.bytes.toList.drop 16) 0) ∗
     ptsTo (ab 0 + 168#64) .full padRes ∗
     PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pk.serialize privBytes preKeyId ∗
     ptsTo (sretPtr + 8#64) .full pad40 ∗
     ptsTo roAddr .discarded oneTimePreKeysDirBytes ∗
     ptsToUninit sretPtr 8 ∗
     DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full changed) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o))
        .erased ext {} cliKeygenPubOpk_l2 ab post post (fun o _ => onExit o) 3
        [Val.int .w64 sretPtr, Val.int .w64 (ab 0 + 176#64), Val.int .w64 pubDirPtr,
         Val.int .w64 (BitVec.zeroExtend 64 preKeyId)] := by
  intro post
  prog_enter
  prog_steps_block
  have hReclaim128 :
      (ptsToU64 (ab 0 + 128#64) .full resultOkNeg2Word ∗
       AtomSep.ptsToU128 (ab 0 + 136#64) .full (AsmCore.word128OfBytesLE (pk.bytes.toList.take 16) 0) ∗
       AtomSep.ptsToU128 (ab 0 + 152#64) .full (AsmCore.word128OfBytesLE (pk.bytes.toList.drop 16) 0) ∗
       ptsTo (ab 0 + 168#64) .full padRes) ⊢
        |==> (ptsToUninit (ab 0 + 128#64) 24 ∗ ptsToUninit (ab 0 + 152#64) 24) := by
    have h1u := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 128#64) resultOkNeg2Word
    have h2u := bupd_ptsTo_to_uninit (ab 0 + 136#64) (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (pk.bytes.toList.take 16) 0))
    have h3u := bupd_ptsTo_to_uninit (ab 0 + 152#64) (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (pk.bytes.toList.drop 16) 0))
    have h4u := bupd_ptsTo_to_uninit (ab 0 + 168#64) padRes
    refine Entails.trans (AtomSep.bupd_pair h1u (AtomSep.bupd_pair h2u (AtomSep.bupd_pair h3u h4u))) (AtomSep.bupd_mono ?_)
    rw [leBytes128_word128OfBytesLE (by simp), leBytes128_word128OfBytesLE (by simp)]
    simp only [List.length_take, List.length_drop, List.Vector.toList_length, hPadRes]
    have h1 : (ab 0 + 128#64) + 8#64 = ab 0 + 136#64 := by bv_omega
    have h2 : (ab 0 + 152#64) + 16#64 = ab 0 + 168#64 := by bv_omega
    rw [← h1, ← h2]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 128#64) 8 ∗ ptsToUninit (ab 0 + 128#64 + 8#64) 16) ∗
          (ptsToUninit (ab 0 + 152#64) 16 ∗ ptsToUninit (ab 0 + 152#64 + 16#64) 8)) ?_
    rw [AtomSep.ptsToUninit_add (addr := ab 0 + 128#64) (m := 8) (n := 16) (by omega),
        AtomSep.ptsToUninit_add (addr := ab 0 + 152#64) (m := 16) (n := 8) (by omega)]
    exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 128#64) .full resultOkNeg2Word ∗
         AtomSep.ptsToU128 (ab 0 + 136#64) .full (AsmCore.word128OfBytesLE (pk.bytes.toList.take 16) 0) ∗
         AtomSep.ptsToU128 (ab 0 + 152#64) .full (AsmCore.word128OfBytesLE (pk.bytes.toList.drop 16) 0) ∗
         ptsTo (ab 0 + 168#64) .full padRes) ∗ _) ?_
  refine bupd_reclaim_in_wpOps hReclaim128 ?_
  -- Call 4: decimal(ab 0 + 128#64, preKeyId)
  have hA128Bd24 : (ab 0 + 128#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  prog_ext_call! (hCall4 (ab 0 + 128#64)) => _
  -- Unpack decimal Vec at ab 0 + 128#64
  refine Entails.trans (by sep_perm :
    _ ⊢ RustVecU8Own (MallocngBlock γ) (ab 0 + 128#64) .full (decimalBytes preKeyId.toNat) ∗ _) ?_
  refine Entails.trans (sepConj_mono (unpack_dec_vec γ (ab 0 + 128#64) _ hDecPos) Entails.rfl) ?_
  refine pull_exists_l fun decPtr => ?_
  refine pull_exists_l fun decCap => ?_
  rw [sepConj_assoc]
  apply AtomSep.pure_sepConj_elim_left
  intro ⟨hDecCap1, hDecCap63, hDecLenLe, hDecPtrNe, hDecPtrBnd⟩
  -- Load decPtr, decLen; prepare path(ab 0 + 96#64, roAddr, 17, decPtr, decLen)
  have h136d : ab 0 + 128#64 + 8#64 = ab 0 + 136#64 := by bv_omega
  have h144d : ab 0 + 128#64 + 16#64 = ab 0 + 144#64 := by bv_omega
  rw [h136d, h144d]
  prog_steps_block
  rw [hSa5]
  -- Reclaim ab 0 + 96..128 (32 B) -> split into [96, 120) (24 B) + [120, 128) (8 B)
  have hReclaim96 :
      (ptsTo (ab 0 + 96#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (pk.bytes.toList.take 16) 0)) ∗
       ptsTo (ab 0 + 112#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (pk.bytes.toList.drop 16) 0))) ⊢
        |==> (ptsToUninit (ab 0 + 96#64) 24 ∗ ptsToUninit (ab 0 + 120#64) 8) := by
    refine Entails.trans (AtomSep.bupd_pair
      (bupd_ptsTo_to_uninit (ab 0 + 96#64) (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (pk.bytes.toList.take 16) 0)))
      (bupd_ptsTo_to_uninit (ab 0 + 112#64) (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (pk.bytes.toList.drop 16) 0))))
      (AtomSep.bupd_mono ?_)
    rw [leBytes128_word128OfBytesLE (by simp), leBytes128_word128OfBytesLE (by simp)]
    simp only [List.length_take, List.length_drop, List.Vector.toList_length]
    change ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 16 ⊢ _
    have h1 : (ab 0 + 96#64) + 16#64 = ab 0 + 112#64 := by bv_omega
    have h2 : ab 0 + 96#64 + 24#64 = ab 0 + 120#64 := by bv_omega
    rw [← h1, ← h2,
        ← AtomSep.ptsToUninit_add (addr := ab 0 + 96#64) (m := 16) (n := 16) (by omega),
        ← AtomSep.ptsToUninit_add (addr := ab 0 + 96#64) (m := 24) (n := 8) (by omega)]
    exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 96#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (pk.bytes.toList.take 16) 0)) ∗
         ptsTo (ab 0 + 112#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (pk.bytes.toList.drop 16) 0))) ∗ _) ?_
  refine bupd_reclaim_in_wpOps hReclaim96 ?_
  -- Call 6: path(ab 0 + 96#64, roAddr, 17, decPtr, decLen)
  have hA96Bd : (ab 0 + 96#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hDecPtrBndLen : decPtr.toNat + (decimalBytes preKeyId.toNat).length ≤ 2 ^ 64 := by omega
  prog_ext_call! (hCall6 (ab 0 + 96#64, decPtr)) => _
  dsimp only []
  -- Call 7: dir_put_string(pubDirPtr, ab 0 + 96#64, ab 0)
  prog_steps_block
  prog_ext_call! (hCall7 (ab 0 + 96#64, ab 0)) => _
  dsimp only []
  -- Load decCap from ab 0 + 128#64, branch decCap == 0 -> false -> blk 4
  prog_steps_block
  prog_branch_false
  -- blk 4: reclaim decPtr buffer (decLen + (decCap - decLen) = decCap) and call rust_dealloc
  prog_enter
  prog_steps_block
  have hReclaimDec :
      (ptsTo decPtr .full (decimalBytes preKeyId.toNat) ∗
       ptsToUninit (decPtr + BitVec.ofNat 64 (decimalBytes preKeyId.toNat).length)
         (decCap - (decimalBytes preKeyId.toNat).length)) ⊢
        |==> ptsToUninit decPtr decCap := by
    refine Entails.trans (sepConj_mono (bupd_ptsTo_to_uninit decPtr _) Entails.rfl) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    rw [← AtomSep.ptsToUninit_add (by omega)]
    rw [show (decimalBytes preKeyId.toNat).length +
        (decCap - (decimalBytes preKeyId.toNat).length) = decCap by omega]
    exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo decPtr .full (decimalBytes preKeyId.toNat) ∗
         ptsToUninit (decPtr + BitVec.ofNat 64 (decimalBytes preKeyId.toNat).length)
           (decCap - (decimalBytes preKeyId.toNat).length)) ∗ _) ?_
  refine bupd_reclaim_in_wpOps hReclaimDec ?_
  prog_ext_call! (hCall3 (decPtr, decCap, remP5, remS5)) => _
  dsimp only []
  prog_term
  -- blk 5: store resultOkNeg2Word at sretPtr, return []
  prog_enter
  prog_steps_block
  dsimp only [post, matchGprList, Val.encodeLE]
  have hReclaimAlloca :
      (ptsToUninit (ab 0) 24 ∗
       ptsToU64 (ab 0 + 24#64) .full (ab 0 + 60#64) ∗
       ptsToU64 (ab 0 + 32#64) .full 4#64 ∗
       ptsToU64 (ab 0 + 40#64) .full pkSerPtr ∗
       ptsToU64 (ab 0 + 48#64) .full 33#64 ∗
       ptsToUninit (ab 0 + 56#64) 4 ∗
       ptsTo (ab 0 + 60#64) .full (le32 preKeyId) ∗
       PublicKeyAt (ab 0 + 64#64) .full pk ∗
       ptsToUninit (ab 0 + 96#64) 24 ∗
       ptsToUninit (ab 0 + 120#64) 8 ∗
       ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 decCap) ∗
       ptsToU64 (ab 0 + 136#64) .full decPtr ∗
       ptsToU64 (ab 0 + 144#64) .full (BitVec.ofNat 64 (decimalBytes preKeyId.toNat).length) ∗
       ptsToUninit (ab 0 + 152#64) 24) ⊢
        |==> ptsToUninit (ab 0) 176 := by
    have hUnPk : PublicKeyAt (ab 0 + 64#64) .full pk ⊢ |==> ptsToUninit (ab 0 + 64#64) 32 := by
      unfold PublicKeyAt
      apply AtomSep.pure_sepConj_elim_left; intro _
      have h := bupd_ptsTo_to_uninit (ab 0 + 64#64) pk.bytes.toList
      simpa using h
    have hUn60 : ptsTo (ab 0 + 60#64) .full (le32 preKeyId) ⊢
        |==> ptsToUninit (ab 0 + 60#64) 4 := by
      have h := bupd_ptsTo_to_uninit (ab 0 + 60#64) (le32 preKeyId)
      simpa [le32] using h
    have hb24 := AtomSep.bupd_pair (ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 24#64) (ab 0 + 60#64))
      (ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 32#64) 4#64)
    have hb40 := AtomSep.bupd_pair (ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 40#64) pkSerPtr)
      (ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 48#64) 33#64)
    have hb128 := AtomSep.bupd_pair (ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 128#64) (BitVec.ofNat 64 decCap))
      (AtomSep.bupd_pair (ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 136#64) decPtr)
        (ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 144#64) (BitVec.ofNat 64 (decimalBytes preKeyId.toNat).length)))
    have hbA := AtomSep.bupd_pair (AtomSep.bupd_pair hb24 hb40) (AtomSep.bupd_pair hUn60 hUnPk)
    have hbAll := AtomSep.bupd_pair hbA hb128
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hbAll (Entails.rfl :
        (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 56#64) 4 ∗
         ptsToUninit (ab 0 + 96#64) 24 ∗ ptsToUninit (ab 0 + 120#64) 8 ∗
         ptsToUninit (ab 0 + 152#64) 24) ⊢ _)) ?_)
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    have m1 : (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
        ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
        ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 4 ∗
        ptsToUninit (ab 0 + 60#64) 4 ∗ ptsToUninit (ab 0 + 64#64) 32 ∗
        ptsToUninit (ab 0 + 96#64) 24 ∗ ptsToUninit (ab 0 + 120#64) 8 ∗
        ptsToUninit (ab 0 + 128#64) 8 ∗ ptsToUninit (ab 0 + 136#64) 8 ∗
        ptsToUninit (ab 0 + 144#64) 8 ∗ ptsToUninit (ab 0 + 152#64) 24) ⊢
        ptsToUninit (ab 0) 176 := by
      have hSeg : ∀ a m n, m + n ≤ 2 ^ 64 →
          ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) :=
        fun a m n h => AtomSep.ptsToUninit_add (addr := a) (m := m) (n := n) h
      have h0_32 : ptsToUninit (ab 0) 32 = (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 8) :=
        hSeg (ab 0) 24 8 (by decide)
      have h32_16 : ptsToUninit (ab 0 + 32#64) 16 = (ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8) := by
        simpa only [show ab 0 + 32#64 + 8#64 = ab 0 + 40#64 by bv_omega] using hSeg (ab 0 + 32#64) 8 8 (by decide)
      have h48_12 : ptsToUninit (ab 0 + 48#64) 12 = (ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 4) := by
        simpa only [show ab 0 + 48#64 + 8#64 = ab 0 + 56#64 by bv_omega] using hSeg (ab 0 + 48#64) 8 4 (by decide)
      have h60_36 : ptsToUninit (ab 0 + 60#64) 36 = (ptsToUninit (ab 0 + 60#64) 4 ∗ ptsToUninit (ab 0 + 64#64) 32) := by
        simpa only [show ab 0 + 60#64 + 4#64 = ab 0 + 64#64 by bv_omega] using hSeg (ab 0 + 60#64) 4 32 (by decide)
      have h96_32 : ptsToUninit (ab 0 + 96#64) 32 = (ptsToUninit (ab 0 + 96#64) 24 ∗ ptsToUninit (ab 0 + 120#64) 8) := by
        simpa only [show ab 0 + 96#64 + 24#64 = ab 0 + 120#64 by bv_omega] using hSeg (ab 0 + 96#64) 24 8 (by decide)
      have h128_16 : ptsToUninit (ab 0 + 128#64) 16 = (ptsToUninit (ab 0 + 128#64) 8 ∗ ptsToUninit (ab 0 + 136#64) 8) := by
        simpa only [show ab 0 + 128#64 + 8#64 = ab 0 + 136#64 by bv_omega] using hSeg (ab 0 + 128#64) 8 8 (by decide)
      have h144_32 : ptsToUninit (ab 0 + 144#64) 32 = (ptsToUninit (ab 0 + 144#64) 8 ∗ ptsToUninit (ab 0 + 152#64) 24) := by
        simpa only [show ab 0 + 144#64 + 8#64 = ab 0 + 152#64 by bv_omega] using hSeg (ab 0 + 144#64) 8 24 (by decide)
      have h0_48 : ptsToUninit (ab 0) 48 = (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 16) :=
        hSeg (ab 0) 32 16 (by decide)
      have h48_48 : ptsToUninit (ab 0 + 48#64) 48 = (ptsToUninit (ab 0 + 48#64) 12 ∗ ptsToUninit (ab 0 + 60#64) 36) := by
        simpa only [show ab 0 + 48#64 + 12#64 = ab 0 + 60#64 by bv_omega] using hSeg (ab 0 + 48#64) 12 36 (by decide)
      have h96_48 : ptsToUninit (ab 0 + 96#64) 48 = (ptsToUninit (ab 0 + 96#64) 32 ∗ ptsToUninit (ab 0 + 128#64) 16) := by
        simpa only [show ab 0 + 96#64 + 32#64 = ab 0 + 128#64 by bv_omega] using hSeg (ab 0 + 96#64) 32 16 (by decide)
      have h0_96 : ptsToUninit (ab 0) 96 = (ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 48) :=
        hSeg (ab 0) 48 48 (by decide)
      have h96_80 : ptsToUninit (ab 0 + 96#64) 80 = (ptsToUninit (ab 0 + 96#64) 48 ∗ ptsToUninit (ab 0 + 144#64) 32) := by
        simpa only [show ab 0 + 96#64 + 48#64 = ab 0 + 144#64 by bv_omega] using hSeg (ab 0 + 96#64) 48 32 (by decide)
      have h0_176 : ptsToUninit (ab 0) 176 = (ptsToUninit (ab 0) 96 ∗ ptsToUninit (ab 0 + 96#64) 80) :=
        hSeg (ab 0) 96 80 (by decide)
      rw [h0_176, h0_96, h96_80, h0_48, h48_48, h96_48, h0_32, h32_16, h48_12, h60_36, h96_32, h128_16, h144_32]
      sep_perm
    exact Entails.trans (by sep_perm) m1
  have hHeap : DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP5 remS5 ⊢
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - pubOpkPoolPhys changed.length)
          (remSlots6400 - pubOpkPoolSlots6400 changed.length) :=
    deserHeap0_mono γ pl hHeapLeP hHeapLeS
  have hAlloca : ptsToUninit (ab 0) 176 ⊢
      midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenPubOpk_l2.allocas ab := by
    dsimp only [midAllocaRes, midAllocaResAux, cliKeygenPubOpk_l2, AllocaSlot.size]
    refine pure_sepConj_intro_left hAb0 ?_
    change _ ⊢ ptsToUninit (ab 0) 176 ∗ emp
    rw [AtomSep.sepConj_emp]
    exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0) 24 ∗
         ptsToU64 (ab 0 + 24#64) .full (ab 0 + 60#64) ∗
         ptsToU64 (ab 0 + 32#64) .full 4#64 ∗
         ptsToU64 (ab 0 + 40#64) .full pkSerPtr ∗
         ptsToU64 (ab 0 + 48#64) .full 33#64 ∗
         ptsToUninit (ab 0 + 56#64) 4 ∗
         ptsTo (ab 0 + 60#64) .full (le32 preKeyId) ∗
         PublicKeyAt (ab 0 + 64#64) .full pk ∗
         ptsToUninit (ab 0 + 96#64) 24 ∗
         ptsToUninit (ab 0 + 120#64) 8 ∗
         ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 decCap) ∗
         ptsToU64 (ab 0 + 136#64) .full decPtr ∗
         ptsToU64 (ab 0 + 144#64) .full (BitVec.ofNat 64 (decimalBytes preKeyId.toNat).length) ∗
         ptsToUninit (ab 0 + 152#64) 24) ∗ _) ?_
  refine Entails.trans (sepConj_mono hReclaimAlloca Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  refine Entails.trans (sepConj_mono hAlloca Entails.rfl) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo sretPtr .full (AsmCore.leBytes64 resultOkNeg2Word) ∗
         ptsTo (sretPtr + 8#64) .full pad40) ∗ _) ?_
  refine Entails.trans (sepConj_mono (pack_ok_unit_result γ sretPtr hsret pad40 hpad40) Entails.rfl) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP5 remS5 ∗ _) ?_
  refine Entails.trans (sepConj_mono hHeap Entails.rfl) ?_
  sep_cancel

/-- Pooled `PublicFiles::one_time_pre_key` (`C10`, atom form) on `DeserHeap0`. -/
theorem cli_pub_one_time_pre_key_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (proto : ProtocolKeygenContracts onExit pl ctx γ)
    (sretPtr pubDirPtr pathPtr recPtr : BitVec 64) (pathLen : Nat) (dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (pk : PublicKey) (privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliPublicFilesOneTimePreKeyAtom.id) ctx
      (cliPublicFilesOneTimePreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr recPtr pathLen dqRec
        changed pk privBytes preKeyId gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let _ := hplR
  let _ := hrt
  by_cases hOk : sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ changed.length ≤ 256 ∧
      pubOpkPoolPhys changed.length ≤ remPhys ∧
      pubOpkPoolSlots6400 changed.length ≤ remSlots6400
  case neg =>
    refine abiCallOk_of_pre_false fun rb => ?_
    dsimp only [cliPublicFilesOneTimePreKeyDeserSpec]
    apply AtomSep.pure_sepConj_elim_left; intro ⟨_, _, _, h1, h2, h3, h4⟩
    exact False.elim (hOk ⟨h1, h2, h3, h4⟩)
  rcases hOk with ⟨hsret, hch, hPhys, hSlots⟩
  have hDecPos : 1 ≤ (decimalBytes preKeyId.toNat).length := extDecimalBytes_length_pos _
  have hDecLe10 : (decimalBytes preKeyId.toNat).length ≤ 10 :=
    extDecimalBytes_u32_le_ten preKeyId.isLt
  have hPathMono := pathPool_17_le hDecLe10
  have hPhys33 : poolAllocPhys 33 ≤ remPhys := by unfold pubOpkPoolPhys at hPhys; omega
  have hSlots33 : poolAllocSlots6400 33 ≤ remSlots6400 := by unfold pubOpkPoolSlots6400 at hSlots; omega
  have hPhys37 : poolAllocPhys 37 ≤ remPhys - poolAllocPhys 33 := by
    unfold pubOpkPoolPhys at hPhys; omega
  have hSlots37 : poolAllocSlots6400 37 ≤ remSlots6400 - poolAllocSlots6400 33 := by
    unfold pubOpkPoolSlots6400 at hSlots; omega
  let roAddr := pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id
  let symAddr : SymId → BitVec 64 := fun s =>
    match s with
    | 0 => pl.symAddr preKeyRecordPublicKeySym
    | 1 => pl.symAddr publicKeySerializeSym
    | 2 => pl.atomAddr cliSliceConcatAtom.id
    | 3 => pl.symAddr rustDeallocSym
    | 4 => pl.atomAddr cliDecimalAtom.id
    | 5 => roAddr
    | 6 => pl.atomAddr cliPathAtom.id
    | 7 => pl.atomAddr cliDirPutStringAtom.id
    | 10 => pl.atomAddr cliPublicFilesOneTimePreKeyAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat := fun s =>
    match s with
    | 0 => 112
    | 1 => 32 + 4880
    | 2 => 128 + 4880
    | 3 => 1680
    | 4 => 960 + 4960
    | 6 => 240 + 4960
    | 7 => 240 + 4960
    | 10 => cliKeygenPubOpk_hints.frameSize + (960 + 4960)
    | _ => 0
  obtain ⟨rp1, hrp1⟩ : ∃ x, x = remPhys - poolAllocPhys 33 := ⟨_, rfl⟩
  obtain ⟨rs1, hrs1⟩ : ∃ x, x = remSlots6400 - poolAllocSlots6400 33 := ⟨_, rfl⟩
  obtain ⟨remP2, hremP2⟩ : ∃ x, x = rp1 - poolAllocPhys 37 := ⟨_, rfl⟩
  obtain ⟨remS2, hremS2⟩ : ∃ x, x = rs1 - poolAllocSlots6400 37 := ⟨_, rfl⟩
  obtain ⟨remP3, hremP3⟩ : ∃ x, x = remP2 - DECIMAL_POOL_PHYS := ⟨_, rfl⟩
  obtain ⟨remS3, hremS3⟩ : ∃ x, x = remS2 - DECIMAL_POOL_SLOTS6400 := ⟨_, rfl⟩
  obtain ⟨remP4, hremP4⟩ : ∃ x, x = remP3 - pathPoolPhys oneTimePreKeysDirBytes.length (decimalBytes preKeyId.toNat).length := ⟨_, rfl⟩
  obtain ⟨remS4, hremS4⟩ : ∃ x, x = remS3 - pathPoolSlots6400 oneTimePreKeysDirBytes.length (decimalBytes preKeyId.toNat).length := ⟨_, rfl⟩
  obtain ⟨remP5, hremP5⟩ : ∃ x, x = remP4 - dirPutStringPoolPhys changed.length := ⟨_, rfl⟩
  obtain ⟨remS5, hremS5⟩ : ∃ x, x = remS4 - dirPutStringPoolSlots6400 changed.length := ⟨_, rfl⟩
  have hPhysDec : DECIMAL_POOL_PHYS ≤ remP2 := by
    unfold pubOpkPoolPhys at hPhys; omega
  have hSlotsDec : DECIMAL_POOL_SLOTS6400 ≤ remS2 := by
    unfold pubOpkPoolSlots6400 at hSlots; omega
  have hPhysPath : pathPoolPhys oneTimePreKeysDirBytes.length
      (decimalBytes preKeyId.toNat).length ≤ remP3 := by
    unfold pubOpkPoolPhys at hPhys; omega
  have hSlotsPath : pathPoolSlots6400 oneTimePreKeysDirBytes.length
      (decimalBytes preKeyId.toNat).length ≤ remS3 := by
    unfold pubOpkPoolSlots6400 at hSlots; omega
  have hPhysPut : dirPutStringPoolPhys changed.length ≤ remP4 := by
    unfold pubOpkPoolPhys at hPhys; omega
  have hSlotsPut : dirPutStringPoolSlots6400 changed.length ≤ remS4 := by
    unfold pubOpkPoolSlots6400 at hSlots; omega
  -- V4 callee pre/post families (budget bounds proved above, kept out of pure_guard)
  let pubKeyPre : BitVec 64 → BitVec 64 → List (BitVec 64) → SepProp := fun dst x8 xs => match xs with
    | [x0] =>
      ⌜x8 = dst ∧ x0 = recPtr ∧ dst.toNat + 48 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst 48 ∗
      PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pk.serialize privBytes preKeyId
    | _ => ⌜False⌝
  let pubKeyPost : BitVec 64 → BitVec 64 → List (BitVec 64) → SepProp := fun dst _ _ =>
    ResultNeg2Own (MallocngBlock γ) 32 PublicKeyAt dst .full (PublicKey.deserialize pk.serialize) ∗
    PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pk.serialize privBytes preKeyId
  let serPkPre : BitVec 64 → List (BitVec 64) → SepProp := fun pkP xs => match xs with
    | [x0] =>
      ⌜x0 = pkP⌝ ∗
      PublicKeyAt pkP .full pk ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
    | _ => ⌜False⌝
  let serPkPost : BitVec 64 → List (BitVec 64) → List (BitVec 64) → SepProp := fun pkP _ rs => match rs with
    | [r0, r1] =>
      PublicKeyAt pkP .full pk ∗
      BoxSliceRegsOwn (MallocngBlock γ) r0 r1 pk.serialize ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1
    | _ => ⌜False⌝
  let concatPre : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) → List (BitVec 64) → SepProp :=
    fun p xs => match xs with
    | [x0, x1, x2] =>
      ⌜x0 = p.1 ∧ x1 = p.2.1 ∧ x2 = 2#64 ∧
        p.1.toNat + 24 ≤ 2 ^ 64 ∧ p.2.1.toNat + 32 ≤ 2 ^ 64 ∧
        p.2.2.1.toNat + 4 ≤ 2 ^ 64 ∧ p.2.2.2.toNat + 33 ≤ 2 ^ 64⌝ ∗
      ptsToUninit p.1 24 ∗
      ptsTo p.2.1 .full (AsmCore.leBytes64 p.2.2.1) ∗
      ptsTo (p.2.1 + 8#64) .full (AsmCore.leBytes64 4#64) ∗
      ptsTo (p.2.1 + 16#64) .full (AsmCore.leBytes64 p.2.2.2) ∗
      ptsTo (p.2.1 + 24#64) .full (AsmCore.leBytes64 33#64) ∗
      ptsTo p.2.2.1 .full (AsmCore.leBytes32 preKeyId) ∗
      ptsTo p.2.2.2 .full pk.serialize ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1
    | _ => ⌜False⌝
  let concatPost : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) → List (BitVec 64) → List (BitVec 64) → SepProp :=
    fun p _ _ =>
      RustVecU8Own (MallocngBlock γ) p.1 .full (le32 preKeyId ++ pk.serialize) ∗
      ptsToU64 p.2.1 .full p.2.2.1 ∗
      ptsToU64 (p.2.1 + 8#64) .full 4#64 ∗
      ptsToU64 (p.2.1 + 16#64) .full p.2.2.2 ∗
      ptsToU64 (p.2.1 + 24#64) .full 33#64 ∗
      ptsTo p.2.2.1 .full (le32 preKeyId) ∗
      ptsTo p.2.2.2 .full pk.serialize ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP2 remS2
  let deallocPre : (BitVec 64 × Nat × Nat × Nat) → List (BitVec 64) → SepProp := fun p xs => match xs with
    | [x0, _, _] =>
      ⌜x0 = p.1 ∧ p.1 ≠ 0#64⌝ ∗
      ptsToUninit p.1 p.2.1 ∗ MallocngBlock γ p.1 p.2.1 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor p.2.2.1 p.2.2.2
    | _ => ⌜False⌝
  let deallocPost : (BitVec 64 × Nat × Nat × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp :=
    fun p _ _ => emp ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor p.2.2.1 p.2.2.2
  let decPre : BitVec 64 → List (BitVec 64) → SepProp := fun dst xs => match xs with
    | [x0, x1] =>
      ⌜x0 = dst ∧ x1 = BitVec.zeroExtend 64 preKeyId ∧ dst.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst 24 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP2 remS2
    | _ => ⌜False⌝
  let decPost : BitVec 64 → List (BitVec 64) → List (BitVec 64) → SepProp := fun dst _ _ =>
    RustVecU8Own (MallocngBlock γ) dst .full (decimalBytes preKeyId.toNat) ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP3 remS3
  let pathPre : (BitVec 64 × BitVec 64) → List (BitVec 64) → SepProp := fun p xs => match xs with
    | [x0, x1, x2, x3, x4] =>
      ⌜x0 = p.1 ∧ x1 = roAddr ∧ x2 = 17#64 ∧
        x3 = p.2 ∧ x4 = BitVec.ofNat 64 (decimalBytes preKeyId.toNat).length ∧
        p.1.toNat + 24 ≤ 2 ^ 64 ∧
        roAddr.toNat + oneTimePreKeysDirBytes.length ≤ 2 ^ 64 ∧
        p.2.toNat + (decimalBytes preKeyId.toNat).length ≤ 2 ^ 64⌝ ∗
      ptsToUninit p.1 24 ∗
      ptsTo roAddr .discarded oneTimePreKeysDirBytes ∗
      ptsTo p.2 .full (decimalBytes preKeyId.toNat) ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP3 remS3
    | _ => ⌜False⌝
  let pathPost : (BitVec 64 × BitVec 64) → List (BitVec 64) → List (BitVec 64) → SepProp := fun p _ _ =>
    RustVecU8Own (MallocngBlock γ) p.1 .full
      (pathBytes oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat)) ∗
    ptsTo roAddr .discarded oneTimePreKeysDirBytes ∗
    ptsTo p.2 .full (decimalBytes preKeyId.toNat) ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP4 remS4
  let putPre : (BitVec 64 × BitVec 64) → List (BitVec 64) → SepProp := fun p xs => match xs with
    | [x0, x1, x2] =>
      ⌜x0 = pubDirPtr ∧ x1 = p.1 ∧ x2 = p.2⌝ ∗
      DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full changed ∗
      RustVecU8Own (MallocngBlock γ) p.1 .full
        (pathBytes oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat)) ∗
      RustVecU8Own (MallocngBlock γ) p.2 .full (le32 preKeyId ++ pk.serialize) ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP4 remS4
    | _ => ⌜False⌝
  let putPost : (BitVec 64 × BitVec 64) → List (BitVec 64) → List (BitVec 64) → SepProp := fun p _ _ =>
    DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full
      (dirUpsert changed (pathBytes oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat))
        (le32 preKeyId ++ pk.serialize)) ∗
    ptsToUninit p.1 24 ∗ ptsToUninit p.2 24 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP5 remS5
  let ext0 : Arm64EnvCtx := Arm64EnvCtx.empty symAddr cliKeygenPubOpk_ccTable
  let ext1 := ext0.withCallFam 0 1 (fun x => mkV4SretSpec 1 1 (pubKeyPre x) (pubKeyPost x))
  let ext2 := ext1.withCallFam 1 2 (fun x => mkV4GprSpec 2 1 2 (serPkPre x) (serPkPost x))
  let ext3 := ext2.withCallFam 2 3 (fun x => mkV4GprSpec 3 3 1 (concatPre x) (concatPost x))
  let ext4 := ext3.withCallFam 3 4 (fun x => mkV4GprSpec 4 3 0 (deallocPre x) (deallocPost x))
  let ext5 := ext4.withCallFam 4 5 (fun x => mkV4GprSpec 5 2 0 (decPre x) (decPost x))
  let ext6 := ext5.withCallFam 6 6 (fun x => mkV4GprSpec 6 5 0 (pathPre x) (pathPost x))
  let ext := ext6.withCallFam 7 4 (fun x => mkV4GprSpec 4 3 0 (putPre x) (putPost x))
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty symAddr cliKeygenPubOpk_ccTable stackOf
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCallFam_sret (sym := 0) (ccId := 1) (nArgs := 1)
      (abiSpec := fun sretP => preKeyRecordPublicKeySpec (MallocngBlock γ) sretP recPtr dqRec
        pk.serialize privBytes preKeyId)
      (preFn := pubKeyPre) (postFn := pubKeyPost)
      hExt0 (by change cliKeygenPubOpk_ccTable.lookup 1 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by
        dsimp only [pubKeyPre, aapcs64GprVals, preKeyRecordPublicKeySpec]
        apply AtomSep.pure_sepConj_elim_left; intro ⟨h0, h1, h2⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, by rw [publicKey_serialize_length]; decide +kernel⟩ Entails.rfl)
      (fun _ _ _ => by dsimp only [pubKeyPost, aapcs64GprVals, preKeyRecordPublicKeySpec]; exact Entails.rfl)
      (fun sretP => proto.pre_key_record_public_key_ok sretP recPtr dqRec
        pk.serialize privBytes preKeyId)
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 1) (nRets := 2)
      (abiSpec := fun pkP => publicKeySerializeDeserSpec γ pl pkP .full pk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (preFn := serPkPre) (postFn := serPkPost)
      hExt1 (by change cliKeygenPubOpk_ccTable.lookup 2 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by
        dsimp only [serPkPre, aapcs64GprVals, publicKeySerializeDeserSpec]
        apply AtomSep.pure_sepConj_elim_left; intro h0
        exact pure_sepConj_intro_left ⟨h0, hPhys33, hSlots33⟩ Entails.rfl)
      (fun _ _ _ => by
        dsimp only [serPkPost, aapcs64GprVals, publicKeySerializeDeserSpec]
        rw [hrp1, hrs1]; exact Entails.rfl)
      (fun pkP => proto.public_key_serialize_ok pkP .full pk
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  have hExt3 : Arm64ExtSound onExit ctx ext3 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 3) (nRets := 1)
      (abiSpec := fun p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 =>
        sliceConcat2DeserSpec γ pl p.1 p.2.1 p.2.2.1 p.2.2.2 .full .full .full
          (AsmCore.leBytes32 preKeyId) pk.serialize gid0 ma0 m0 paFloor saFloor rp1 rs1)
      (preFn := concatPre) (postFn := concatPost)
      hExt2 (by change cliKeygenPubOpk_ccTable.lookup 3 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by
        dsimp only [concatPre, aapcs64GprVals, sliceConcat2DeserSpec]
        simp only [AtomSep.length_leBytes32, publicKey_serialize_length]
        apply AtomSep.pure_sepConj_elim_left; intro ⟨h0, h1, h2, ha, hb, hc, hd⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, ha, hb, hc, hd, by decide +kernel,
          by simpa only [show 4 + 33 = 37 by rfl, hrp1] using hPhys37,
          by simpa only [show 4 + 33 = 37 by rfl, hrs1] using hSlots37⟩ Entails.rfl)
      (fun _ _ _ => by
        dsimp only [concatPost, aapcs64GprVals, sliceConcat2DeserSpec]
        simp only [publicKey_serialize_length, leBytes32_eq_le32]
        rw [hremP2, hremS2]; exact Entails.rfl)
      (fun p => pool.slice_concat2_ok p.1 p.2.1 p.2.2.1 p.2.2.2 .full .full .full
        (AsmCore.leBytes32 preKeyId) pk.serialize gid0 ma0 m0 paFloor saFloor rp1 rs1)
  have hExt4 : Arm64ExtSound onExit ctx ext4 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 3) (ccId := 4) (nArgs := 3) (nRets := 0)
      (abiSpec := fun p : BitVec 64 × Nat × Nat × Nat =>
        rustDeallocDeserSpec γ pl p.1 p.2.1 gid0 ma0 m0 paFloor saFloor p.2.2.1 p.2.2.2)
      (preFn := deallocPre) (postFn := deallocPost)
      hExt3 (by change cliKeygenPubOpk_ccTable.lookup 4 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by dsimp only [deallocPre, aapcs64GprVals, rustDeallocDeserSpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [deallocPost, aapcs64GprVals, rustDeallocDeserSpec]; sep_cancel)
      (fun p => pool.rust_dealloc_ok p.1 p.2.1 gid0 ma0 m0 paFloor saFloor p.2.2.1 p.2.2.2)
  have hExt5 : Arm64ExtSound onExit ctx ext5 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 4) (ccId := 5) (nArgs := 2) (nRets := 0)
      (abiSpec := fun srP => decimalDeserSpec γ pl srP preKeyId gid0 ma0 m0 paFloor saFloor remP2 remS2)
      (preFn := decPre) (postFn := decPost)
      hExt4 (by change cliKeygenPubOpk_ccTable.lookup 5 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by
        dsimp only [decPre, aapcs64GprVals, decimalDeserSpec]
        apply AtomSep.pure_sepConj_elim_left; intro ⟨h0, h1, h2⟩
        exact pure_sepConj_intro_left ⟨h0, by rw [h1, trunc32_zext64], h2, hPhysDec, hSlotsDec⟩ Entails.rfl)
      (fun _ _ _ => by
        dsimp only [decPost, aapcs64GprVals, decimalDeserSpec]
        rw [hremP3, hremS3]; exact Entails.rfl)
      (fun srP => pool.decimal_ok srP preKeyId gid0 ma0 m0 paFloor saFloor remP2 remS2)
  have hExt6 : Arm64ExtSound onExit ctx ext6 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 6) (ccId := 6) (nArgs := 5) (nRets := 0)
      (abiSpec := fun p : BitVec 64 × BitVec 64 =>
        pathDeserSpec γ pl p.1 roAddr p.2 .discarded .full
          oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat)
          gid0 ma0 m0 paFloor saFloor remP3 remS3)
      (preFn := pathPre) (postFn := pathPost)
      hExt5 (by change cliKeygenPubOpk_ccTable.lookup 6 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by
        dsimp only [pathPre, aapcs64GprVals, pathDeserSpec]
        have hDirLen17 : oneTimePreKeysDirBytes.length = 17 := by decide +kernel
        apply AtomSep.pure_sepConj_elim_left; intro ⟨h0, h1, h2, h3, h4, ha, hb, hc⟩
        exact pure_sepConj_intro_left ⟨h0, h1, by rw [hDirLen17]; exact h2, h3, h4, ha, hb, hc,
          by omega, hPhysPath, hSlotsPath⟩ Entails.rfl)
      (fun _ _ _ => by
        dsimp only [pathPost, aapcs64GprVals, pathDeserSpec]
        rw [hremP4, hremS4]; exact Entails.rfl)
      (fun p => pool.path_ok p.1 roAddr p.2 .discarded .full
        oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat)
        gid0 ma0 m0 paFloor saFloor remP3 remS3)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 7) (ccId := 4) (nArgs := 3) (nRets := 0)
      (abiSpec := fun p : BitVec 64 × BitVec 64 =>
        dirPutStringDeserSpec γ pl pubDirPtr pathPtr p.1 p.2 pathLen changed
          (pathBytes oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat))
          (le32 preKeyId ++ pk.serialize)
          gid0 ma0 m0 paFloor saFloor remP4 remS4)
      (preFn := putPre) (postFn := putPost)
      hExt6 (by change cliKeygenPubOpk_ccTable.lookup 4 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by
        dsimp only [putPre, aapcs64GprVals, dirPutStringDeserSpec]
        apply AtomSep.pure_sepConj_elim_left; intro ⟨h0, h1, h2⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, growReq_le_pow30 hch, hPhysPut, hSlotsPut⟩ Entails.rfl)
      (fun _ _ _ => by
        dsimp only [putPost, aapcs64GprVals, dirPutStringDeserSpec]
        rw [hremP5, hremS5]; exact Entails.rfl)
      (fun p => pool.dir_put_string_ok pubDirPtr pathPtr p.1 p.2 pathLen changed
        (pathBytes oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat))
        (le32 preKeyId ++ pk.serialize)
        gid0 ma0 m0 paFloor saFloor remP4 remS4)
  have hCode : ctx ⊢ CodeAtomLoaded cliPublicFilesOneTimePreKeyAtom pl :=
    Entails.trans hctxK (by unfold CliKeygenLoadedCtx; sep_cancel)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliPublicFilesOneTimePreKeyAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_noVeneers (hplK.no_veneers _))
  let abPred := FrameChunksAbLayout cliKeygenPubOpk_hints.frameSize cliKeygenPubOpk_hints.chunks
  let prog : MidProg := MidProg.add MidProg.empty 10
    { fn := cliKeygenPubOpk_l2, cc := 0, abPred := abPred }
  have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add
      (by change cliKeygenPubOpk_ccTable.lookup 0 = _; decide +kernel) fun envCtx hSa _ _ hCalls =>
      cliKeygenPubOpk_lowerSoundWith onExit pl ctx envCtx (960 + 4960)
        (fun d => stackOf d.sym) hCode hVen
        (by
          intro d hd
          simp only [cliKeygenPubOpk_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
        (by
          intro desc calleeCc sig spec hmem hcc hsig hcall
          simp only [cliKeygenPubOpk_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 0 1 calleeCc sig spec hcc hsig hcall⟩
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 1 2 calleeCc sig spec hcc hsig hcall⟩
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 2 3 calleeCc sig spec hcc hsig hcall⟩
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 3 4 calleeCc sig spec hcc hsig hcall⟩
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 4 5 calleeCc sig spec hcc hsig hcall⟩
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 6 6 calleeCc sig spec hcc hsig hcall⟩
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 7 4 calleeCc sig spec hcc hsig hcall⟩)
        (by
          intro desc hmem
          simp only [cliKeygenPubOpk_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl
          rw [hSa]
          dsimp only [ext, ext6, ext5, ext4, ext3, ext2, ext1, ext0, Arm64EnvCtx.withCallFam,
            Arm64EnvCtx.empty, symAddr, roAddr]
          rw [LinkPlacement.resolveTarget_atom_zero]; rfl)
  let spec := cliPublicFilesOneTimePreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr recPtr pathLen
    dqRec changed pk privBytes preKeyId gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    ⌜xs = [sretPtr, pubDirPtr, recPtr] ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ changed.length ≤ 256 ∧
      pubOpkPoolPhys changed.length ≤ remPhys ∧
      pubOpkPoolSlots6400 changed.length ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 48 ∗
    DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full changed ∗
    PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pk.serialize privBytes preKeyId ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    let keyName := pathBytes oneTimePreKeysDirBytes (decimalBytes preKeyId.toNat)
    let fileVal := le32 preKeyId ++ pk.serialize
    ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) ∗
    DirOwn (MallocngBlock γ) pubDirPtr pathPtr pathLen .full (dirUpsert changed keyName fileVal) ∗
    PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pk.serialize privBytes preKeyId ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - pubOpkPoolPhys changed.length)
      (remSlots6400 - pubOpkPoolSlots6400 changed.length)
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 3) (nRets := 0)
    hLinked (by change cliKeygenPubOpk_ccTable.lookup 0 = _; decide +kernel)
    (by change cliKeygenPubOpk_hints.frameSize + (960 + 4960) ≤ 1400 + 4960; decide +kernel)
    preFn postFn
    (by
      intro rb
      dsimp only [spec, cliPublicFilesOneTimePreKeyDeserSpec, preFn, aapcs64GprVals]
      apply AtomSep.pure_sepConj_elim_left; intro ⟨h0, h1, h2, hsr, hch, hp, hs⟩
      refine pure_sepConj_intro_left ⟨by simp [h0, h1, h2], hsr, hch, hp, hs⟩ ?_
      exact Entails.rfl)
    (by intro _ _; exact Entails.rfl)
    (by
      intro xs hLen
      match xs, hLen with
      | [x0, x1, x2], _ =>
        dsimp only [preFn, postFn]
        have hRoCtx : ctx ⊢ ⌜roAddr.toNat + oneTimePreKeysDirBytes.length ≤ 2 ^ 64⌝ ∗
            ptsTo roAddr .discarded oneTimePreKeysDirBytes :=
          Entails.trans hctxS (Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
            (oneTimePreKeysDirAtom_ptsTo pl))
        refine Entails.trans (sepConj_mono hRoCtx Entails.rfl) ?_
        refine Entails.trans (by sep_perm) ?_
        apply AtomSep.pure_sepConj_elim_left; intro hRoBnd
        refine pull_pure_2 fun ⟨hxs, hsret, hch, hPhys, hSlots⟩ => ?_
        injection hxs with hx0 hxs1; injection hxs1 with hx1 hxs2; injection hxs2 with hx2 _
        subst x0 x1 x2
        rw [show ptsToUninit sretPtr 48 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 40) by
          rw [← AtomSep.ptsToUninit_add (addr := sretPtr) (m := 8) (n := 40) (by omega)]]
        prog_materialize (sretPtr + 8#64); intro pad40 hpad40
        prog_inline; intro ab hAb
        prog_alloca_split (ab 0) into [24, 8, 8, 8, 8, 4, 4, 16, 16, 16, 16, 48]
        refine pull_pure_2 fun hAb0 => ?_
        have hAb0' : (ab 0).toNat + 176 ≤ 2 ^ 64 := hAb0
        have hCall0 : ∀ dst, ext.calls 0 1 (mkV4SretSpec 1 1 (pubKeyPre dst) (pubKeyPost dst)) := fun dst =>
          Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
            (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
              (Arm64EnvCtx.withCallFam_self ext0 0 1 _ dst))))))
        have hCall1 : ∀ pkP, ext.calls 1 2 (mkV4GprSpec 2 1 2 (serPkPre pkP) (serPkPost pkP)) := fun pkP =>
          Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
            (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
              (Arm64EnvCtx.withCallFam_self ext1 1 2 _ pkP)))))
        have hCall2 : ∀ p, ext.calls 2 3 (mkV4GprSpec 3 3 1 (concatPre p) (concatPost p)) := fun p =>
          Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
            (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext2 2 3 _ p))))
        have hCall3 : ∀ p, ext.calls 3 4 (mkV4GprSpec 4 3 0 (deallocPre p) (deallocPost p)) := fun p =>
          Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
            (Arm64EnvCtx.withCallFam_self ext3 3 4 _ p)))
        have hCall4 : ∀ dst, ext.calls 4 5 (mkV4GprSpec 5 2 0 (decPre dst) (decPost dst)) := fun dst =>
          Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
            (Arm64EnvCtx.withCallFam_self ext4 4 5 _ dst))
        have hCall6 : ∀ p, ext.calls 6 6 (mkV4GprSpec 6 5 0 (pathPre p) (pathPost p)) := fun p =>
          Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext5 6 6 _ p)
        have hCall7 : ∀ p, ext.calls 7 4 (mkV4GprSpec 4 3 0 (putPre p) (putPost p)) := fun p =>
          Arm64EnvCtx.withCallFam_self ext6 7 4 _ p
        -- Temporarily open PreKeyRecordOwn to read preKeyId at recPtr + 48#64, then re-pack
        refine Entails.trans (by sep_perm :
          _ ⊢ PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pk.serialize privBytes preKeyId ∗ _) ?_
        refine Entails.trans (sepConj_mono (unpack_preKeyRecord γ recPtr dqRec pk.serialize privBytes preKeyId) Entails.rfl) ?_
        refine pull_exists_l fun padRec => ?_
        rw [sepConj_assoc]
        apply AtomSep.pure_sepConj_elim_left; intro ⟨hRecBnd, hPadRec⟩
        -- blk 0: load preKeyId from recPtr + 48, store to ab 0 + 60, call PreKeyRecord::public_key
        prog_steps_block
        -- Repack PreKeyRecordOwn before call 0
        have hRePackRec :
            (RustVecU8Own (MallocngBlock γ) recPtr dqRec pk.serialize ∗
             RustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec privBytes ∗
             ptsToU32 (recPtr + 48#64) dqRec preKeyId ∗
             ptsTo (recPtr + 52#64) dqRec padRec) ⊢
              PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pk.serialize privBytes preKeyId := by
          unfold PreKeyRecordOwn
          refine Entails.trans ?_ (sepExists_intro _ padRec)
          exact pure_sepConj_intro_left ⟨hRecBnd, hPadRec⟩ Entails.rfl
        refine Entails.trans (by sep_perm :
          _ ⊢ (RustVecU8Own (MallocngBlock γ) recPtr dqRec pk.serialize ∗
               RustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec privBytes ∗
               ptsToU32 (recPtr + 48#64) dqRec preKeyId ∗
               ptsTo (recPtr + 52#64) dqRec padRec) ∗ _) ?_
        refine Entails.trans (sepConj_mono hRePackRec Entails.rfl) ?_
        -- Call 0: PreKeyRecord::public_key (sret = ab 0 + 128#64)
        have hPkSerLen : pk.serialize.length = 33 := publicKey_serialize_length pk
        have hA128Bd : (ab 0 + 128#64).toNat + 48 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        prog_ext_call! (hCall0 (ab 0 + 128#64)) => _
        rw [publicKey_deserialize_serialize pk]
        -- Unpack ResultNeg2Own at ab 0 + 128#64
        refine Entails.trans (by sep_perm :
          _ ⊢ ResultNeg2Own (MallocngBlock γ) 32 PublicKeyAt (ab 0 + 128#64) .full (.ok pk) ∗ _) ?_
        refine Entails.trans (sepConj_mono (unpack_res_pk γ (ab 0 + 128#64) pk) Entails.rfl) ?_
        refine pull_exists_l fun padRes => ?_
        rw [sepConj_assoc]
        apply AtomSep.pure_sepConj_elim_left; intro hPadRes
        -- Loads from ab 0 + 128, + 136, + 152, stores to ab 0 + 96, + 112, branch to blk 1
        have h136eq : ab 0 + 128#64 + 8#64 = ab 0 + 136#64 := by bv_omega
        have h152eq : ab 0 + 128#64 + 24#64 = ab 0 + 152#64 := by bv_omega
        have h168eq : ab 0 + 128#64 + 40#64 = ab 0 + 168#64 := by bv_omega
        rw [h136eq, h152eq, h168eq]
        prog_steps_block
        prog_branch_false
        -- blk 1: load 2 x w128 from ab 0 + 96/+112, store to ab 0 + 64/+80
        prog_steps_block
        -- Pack PublicKeyAt (ab 0 + 64#64) .full pk before call 1
        dsimp only [Val.encodeLE]
        have hA64Bd : (ab 0 + 64#64).toNat + 32 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hPackPk :
            (AtomSep.ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE (pk.bytes.toList.take 16) 0) ∗
             AtomSep.ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE (pk.bytes.toList.drop 16) 0)) ⊢
              PublicKeyAt (ab 0 + 64#64) .full pk := by
          unfold PublicKeyAt
          refine pure_sepConj_intro_left hA64Bd ?_
          have h80 : (ab 0 + 64#64) + 16#64 = ab 0 + 80#64 := by bv_omega
          rw [← h80, ← split_pk_u128]
          exact Entails.rfl
        refine Entails.trans (by sep_perm :
          _ ⊢ (AtomSep.ptsToU128 (ab 0 + 64#64) .full (AsmCore.word128OfBytesLE (pk.bytes.toList.take 16) 0) ∗
               AtomSep.ptsToU128 (ab 0 + 80#64) .full (AsmCore.word128OfBytesLE (pk.bytes.toList.drop 16) 0)) ∗ _) ?_
        refine Entails.trans (sepConj_mono hPackPk Entails.rfl) ?_
        -- Call 1: PublicKey::serialize (ab 0 + 64#64) -> (pkSerPtr, pkSerLen)
        prog_ext_call! (hCall1 (ab 0 + 64#64)) => (pkSerPtr, pkSerLen)
        -- Unpack BoxSliceRegsOwn
        refine Entails.trans (by sep_perm :
          _ ⊢ BoxSliceRegsOwn (MallocngBlock γ) pkSerPtr pkSerLen pk.serialize ∗ _) ?_
        refine Entails.trans (sepConj_mono (unpack_box_slice_33 γ pkSerPtr pkSerLen pk) Entails.rfl) ?_
        rw [sepConj_assoc]
        apply AtomSep.pure_sepConj_elim_left; intro ⟨hPkSerNe, hPkSerBnd, hPkSerLenW⟩
        subst pkSerLen
        -- Build 2-slice array at ab 0 + 24..56 and call slice_concat2
        prog_steps_block
        dsimp only [Val.encodeLE, Val.as64]
        have hA0Bd : (ab 0).toNat + 24 ≤ 2 ^ 64 := by omega
        have hA24Bd : (ab 0 + 24#64).toNat + 32 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hA60Bd : (ab 0 + 60#64).toNat + 4 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have h24_8 : ab 0 + 24#64 + 8#64 = ab 0 + 32#64 := by bv_omega
        have h24_16 : ab 0 + 24#64 + 16#64 = ab 0 + 40#64 := by bv_omega
        have h24_24 : ab 0 + 24#64 + 24#64 = ab 0 + 48#64 := by bv_omega
        rw [← h24_8, ← h24_16, ← h24_24]
        prog_ext_call! (hCall2 (ab 0, ab 0 + 24#64, ab 0 + 60#64, pkSerPtr)) => _retConcat
        dsimp only []
        rw [h24_8, h24_16, h24_24]
        -- Branch 33 == 0 -> false -> blk 2
        prog_steps_block
        -- blk 2: reclaim pk.serialize to ptsToUninit and call rust_dealloc
        prog_enter
        prog_steps_block
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo pkSerPtr .full pk.serialize ∗ _) ?_
        refine bupd_reclaim_in_wpOps (bupd_ptsTo_to_uninit pkSerPtr pk.serialize) ?_
        rw [hPkSerLen]
        prog_ext_call! (hCall3 (pkSerPtr, 33, remP2, remS2)) => _
        dsimp only []
        prog_term
        -- blk 3–5 via opaque helper `pub_opk_blk3`
        refine Entails.trans (by simp only [AtomSep.emp_sepConj]; sep_perm)
          (pub_opk_blk3 (prog := prog) (ext := ext) (ab := ab)
            (roAddr := roAddr) (pkSerPtr := pkSerPtr)
            (hFns3 := rfl) (hFns4 := rfl) (hFns6 := rfl) (hFns7 := rfl)
            (hSa5 := rfl) hAb0' hsret hRoBnd hpad40 hPadRes hDecPos
            (by unfold pubOpkPoolPhys; omega) (by unfold pubOpkPoolSlots6400; omega)
            hCall3 hCall4 hCall6 hCall7))

/-- Pooled `PublicFiles::one_time_pre_key` (`C10`, symbol form) on `DeserHeap0`. -/
theorem cli_pub_one_time_pre_key_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxS : ctx ⊢ CliStoresLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (proto : ProtocolKeygenContracts onExit pl ctx γ)
    (sretPtr pubDirPtr pathPtr recPtr : BitVec 64) (pathLen : Nat) (dqRec : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (pk : PublicKey) (privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr cliPublicFilesOneTimePreKeySym) ctx
      (cliPublicFilesOneTimePreKeyDeserSpec γ pl sretPtr pubDirPtr pathPtr recPtr pathLen dqRec
        changed pk privBytes preKeyId gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_pub_one_time_pre_key]
  exact cli_pub_one_time_pre_key_deser_atom_ok hplR hplK hctxS hctxK hrt pool proto
    sretPtr pubDirPtr pathPtr recPtr pathLen dqRec changed pk privBytes preKeyId
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

end LibsignalBinary.Proofs.Cli.KeygenPublicOpk
