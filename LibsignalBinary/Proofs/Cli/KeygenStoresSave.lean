/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.KeygenPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5KeygenStoresSave1Decomp
import GeneratedLean.VDec.CliV5KeygenStoresSave2Decomp
import GeneratedLean.VDec.CliV5KeygenStoresSave3Decomp

/-!
# Pooled `libsignal-cli` Store `save*` Proofs (`Cli.KeygenStoresSave`)

ProofLib V5 (`v0.92.0`) proofs of `OneTimePreKeyFiles::save`,
`KyberPreKeyFiles::save_one_time`, and `KyberPreKeyFiles::save_last_resort` on `DeserHeap0`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenStoresSave

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac GName AbiSpec AbiCallOk MachineRegs CodeAtomLoaded Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left sepExists_intro)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noVeneers)
open CryptoVerification.RecordCodecs (PreKeyRecordStructure SignedPreKeyRecordStructure)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes SignedPreKeyRecordStructureOwn DirOwn)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirUpsert)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap cliDoReserveAtom)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  cliSpkEncodeToVecAtom cliOneTimePreKeyFilesSaveSym cliOneTimePreKeyFilesSaveAtom
  cliKyberPreKeyFilesSaveOneTimeSym cliKyberPreKeyFilesSaveOneTimeAtom
  cliKyberPreKeyFilesSaveLastResortSym cliKyberPreKeyFilesSaveLastResortAtom
  CliKeygenPlacement CliKeygenLoadedCtx)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  dirPutStringPoolPhys dirPutStringPoolSlots6400
  dirPutStrPoolPhys dirPutStrPoolSlots6400
  cliDecimalAtom cliDirPutStringAtom
  decimalDeserSpec dirPutStringDeserSpec cliDoReserveFreshU8DeserSpec
  KeygenPoolContracts)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  spkEncodeToVecPoolPhys spkEncodeToVecPoolSlots6400
  opkSavePoolPhys opkSavePoolSlots6400
  kpkSaveOtPoolPhys kpkSaveOtPoolSlots6400
  kpkSaveLrPoolPhys kpkSaveLrPoolSlots6400
  cliSpkEncodeToVecDeserSpec
  cliOneTimePreKeyFilesSaveDeserSpec
  cliKyberPreKeyFilesSaveOneTimeDeserSpec
  cliKyberPreKeyFilesSaveLastResortDeserSpec)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own PreKeyRecordOwn ResultNeg2Own ResultNeg2AnyErrOwn resultOkNeg2Word)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  preKeyRecordSerializeSym preKeySerPoolPhys preKeySerPoolSlots6400
  preKeyRecordSerializeDeserSpec ProtocolKeygenContracts)
open VerifiedLibraries.Mallocng (MallocngBlock)
open ProofLib.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5KeygenStoresSave1Decomp (
  cliKeygenStoresSave1_l2 cliKeygenStoresSave1_hints cliKeygenStoresSave1_ccTable
  cliKeygenStoresSave1_lowerSoundWith)
open GeneratedLean.VDec.CliV5KeygenStoresSave2Decomp (
  cliKeygenStoresSave2_l2 cliKeygenStoresSave2_hints cliKeygenStoresSave2_ccTable
  cliKeygenStoresSave2_lowerSoundWith)
open GeneratedLean.VDec.CliV5KeygenStoresSave3Decomp (
  cliKeygenStoresSave3_l2 cliKeygenStoresSave3_hints cliKeygenStoresSave3_ccTable
  cliKeygenStoresSave3_lowerSoundWith)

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
  refine pure_sepConj_intro_left ⟨hsret, by decide, hpad⟩ ?_
  change _ ⊢ (ptsToU64 sretPtr .full resultOkNeg2Word ∗ emp ∗ ptsTo (sretPtr + 8#64) .full pad)
  sep_perm

private theorem growReq_le_pow30 {n : Nat} (hn : n ≤ 256) :
    48 * rawVecGrowOneCap n ≤ 2 ^ 30 := by
  unfold rawVecGrowOneCap; simp only [Nat.max_def]; split <;> omega

private theorem decimalBytes_one : decimalBytes 1 = [0x31#8] := by
  unfold decimalBytes; decide

private theorem poolAllocPhys_eight_eq_one : poolAllocPhys 8 = poolAllocPhys 1 := by decide

private theorem poolAllocSlots6400_eight_eq_one :
    poolAllocSlots6400 8 = poolAllocSlots6400 1 := by decide

private theorem ptsToU128_pair64 (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    ptsToU128 addr dq (hi ++ lo) = (ptsToU64 addr dq lo ∗ ptsToU64 (addr + 8#64) dq hi) := by
  change ptsTo addr dq (AsmCore.leBytes128 (hi ++ lo)) =
    (ptsTo addr dq (AsmCore.leBytes64 lo) ∗ ptsTo (addr + 8#64) dq (AsmCore.leBytes64 hi))
  rw [show AsmCore.leBytes128 (hi ++ lo) = AsmCore.leBytes64 lo ++ AsmCore.leBytes64 hi from
        leBytes128_append64 hi lo,
      AtomSep.ptsTo_append (addr := addr) (dq := dq) (bs1 := AsmCore.leBytes64 lo)
        (bs2 := AsmCore.leBytes64 hi) (by simp only [leBytes64_len]; decide +kernel)]
  simp only [leBytes64_len]

private theorem unpack_res_vec (γ : GName) (dst : BitVec 64) (ser : List (BitVec 8)) :
    ResultNeg2Own (MallocngBlock γ) 24 (RustVecU8Own (MallocngBlock γ)) dst .full (.ok ser) ⊢
      ∃ₛ (pad16 : List (BitVec 8)) (vCap : Nat) (vPtr : BitVec 64),
        ⌜pad16.length = 16 ∧ ser.length ≤ vCap ∧ vCap < 2 ^ 63 ∧
          vPtr ≠ 0#64 ∧ vPtr.toNat + vCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 dst .full resultOkNeg2Word ∗
        ptsToU128 (dst + 8#64) .full (vPtr ++ BitVec.ofNat 64 vCap) ∗
        ptsToU64 (dst + 24#64) .full (BitVec.ofNat 64 ser.length) ∗
        ptsTo (dst + 32#64) .full pad16 ∗
        (if vCap = 0 then emp else ptsTo vPtr .full ser ∗
          ptsToUninit (vPtr + BitVec.ofNat 64 ser.length) (vCap - ser.length) ∗
          MallocngBlock γ vPtr vCap) := by
  dsimp only [ResultNeg2Own]
  refine AtomSep.sepExists_elim fun pad16 => AtomSep.pure_sepConj_elim_left fun ⟨_, _, hpad16⟩ => ?_
  unfold RustVecU8Own
  rw [sepConj_comm (P := ptsToU64 dst .full resultOkNeg2Word), sepConj_assoc]
  refine pull_exists_l fun vCap => pull_exists_l fun vPtr => ?_
  rw [sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, hvLe, hv63, hvNe, hvBd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad16)
  refine Entails.trans ?_ (sepExists_intro _ vCap)
  refine Entails.trans ?_ (sepExists_intro _ vPtr)
  refine pure_sepConj_intro_left ⟨hpad16, hvLe, hv63, hvNe, hvBd⟩ ?_
  have h24 : dst + 8#64 + 16#64 = dst + 24#64 := by bv_omega
  have h32 : dst + BitVec.ofNat 64 (8 + 24) = dst + 32#64 := by bv_omega
  rw [h24, h32, ptsToU128_pair64]
  simp only [↓reduceIte]
  sep_perm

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
        changed id recId pubBytes privBytes
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let _ := hplR; let _ := hrt
  have hCode : ctx ⊢ CodeAtomLoaded cliOneTimePreKeyFilesSaveAtom pl :=
    Entails.trans hctxK (by unfold CliKeygenLoadedCtx; sep_cancel)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliOneTimePreKeyFilesSaveAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hplK.no_veneers _))
  let ser := PreKeyRecordStructure.encode ⟨recId, pubBytes, privBytes⟩
  let rp1 := remPhys - DECIMAL_POOL_PHYS
  let rs1 := remSlots6400 - DECIMAL_POOL_SLOTS6400
  let rp2 := rp1 - preKeySerPoolPhys pubBytes.length privBytes.length
  let rs2 := rs1 - preKeySerPoolSlots6400 pubBytes.length privBytes.length
  let symAddr : SymId → BitVec 64 := fun s =>
    match s with
    | 0 => pl.atomAddr cliDecimalAtom.id
    | 1 => pl.symAddr preKeyRecordSerializeSym
    | 2 => pl.atomAddr cliDirPutStringAtom.id
    | 3 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
    | 10 => pl.atomAddr cliOneTimePreKeyFilesSaveAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat := fun s =>
    match s with
    | 0 => 960 + 4960
    | 1 => 128 + 4960
    | 2 => 240 + 4960
    | 10 => cliKeygenStoresSave1_hints.frameSize + (960 + 4960)
    | _ => 0
  let decPre : BitVec 64 → List (BitVec 64) → SepProp := fun dst xs => match xs with
    | [x0, x1] =>
      ⌜x0 = dst ∧ x1.truncate 32 = id ∧ dst.toNat + 24 ≤ 2 ^ 64 ∧
        DECIMAL_POOL_PHYS ≤ remPhys ∧ DECIMAL_POOL_SLOTS6400 ≤ remSlots6400⌝ ∗
      ptsToUninit dst 24 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
    | _ => ⌜False⌝
  let decPost : BitVec 64 → List (BitVec 64) → List (BitVec 64) → SepProp := fun dst _ _ =>
    RustVecU8Own (MallocngBlock γ) dst .full (decimalBytes id.toNat) ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1
  let serPre : BitVec 64 → BitVec 64 → List (BitVec 64) → SepProp := fun dst x8 xs => match xs with
    | [x0] =>
      ⌜x8 = dst ∧ x0 = recPtr ∧ dst.toNat + 48 ≤ 2 ^ 64 ∧
        pubBytes.length + privBytes.length + 32 ≤ 2 ^ 30 ∧
        preKeySerPoolPhys pubBytes.length privBytes.length ≤ rp1 ∧
        preKeySerPoolSlots6400 pubBytes.length privBytes.length ≤ rs1⌝ ∗
      ptsToUninit dst 48 ∗
      PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pubBytes privBytes recId ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1
    | _ => ⌜False⌝
  let serPost : BitVec 64 → BitVec 64 → List (BitVec 64) → SepProp := fun dst _ _ =>
    ResultNeg2Own (MallocngBlock γ) 24 (RustVecU8Own (MallocngBlock γ)) dst .full (.ok ser) ∗
    PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pubBytes privBytes recId ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp2 rs2
  let putPre : (BitVec 64 × BitVec 64) → List (BitVec 64) → SepProp := fun p xs => match xs with
    | [x0, x1, x2] =>
      ⌜x0 = dirPtr ∧ x1 = p.1 ∧ x2 = p.2 ∧
        48 * rawVecGrowOneCap changed.length ≤ 2 ^ 30 ∧
        dirPutStringPoolPhys changed.length ≤ rp2 ∧
        dirPutStringPoolSlots6400 changed.length ≤ rs2⌝ ∗
      DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full changed ∗
      RustVecU8Own (MallocngBlock γ) p.1 .full (decimalBytes id.toNat) ∗
      RustVecU8Own (MallocngBlock γ) p.2 .full ser ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp2 rs2
    | _ => ⌜False⌝
  let putPost : (BitVec 64 × BitVec 64) → List (BitVec 64) → List (BitVec 64) → SepProp := fun p _ _ =>
    DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full
      (dirUpsert changed (decimalBytes id.toNat) ser) ∗
    ptsToUninit p.1 24 ∗ ptsToUninit p.2 24 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (rp2 - dirPutStringPoolPhys changed.length)
      (rs2 - dirPutStringPoolSlots6400 changed.length)
  let ext0 := Arm64EnvCtx.empty symAddr cliKeygenStoresSave1_ccTable
  let ext1 := ext0.withCallFam 0 1 (fun x => mkV4GprSpec 1 2 0 (decPre x) (decPost x))
  let ext2 := ext1.withCallFam 1 2 (fun x => mkV4SretSpec 2 1 (serPre x) (serPost x))
  let ext3 := ext2.withCallFam 2 3 (fun x => mkV4GprSpec 3 3 0 (putPre x) (putPost x))
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty symAddr cliKeygenStoresSave1_ccTable stackOf
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 2) (nRets := 0)
      (abiSpec := fun dst => decimalDeserSpec γ pl dst id gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (preFn := decPre) (postFn := decPost)
      hExt0 (by change cliKeygenStoresSave1_ccTable.lookup 1 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by dsimp only [decPre, aapcs64GprVals, decimalDeserSpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [decPost, aapcs64GprVals, decimalDeserSpec]; exact Entails.rfl)
      (fun dst => pool.decimal_ok dst id gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv :=
    arm64ExtSound_withCallFam_sret (sym := 1) (ccId := 2) (nArgs := 1)
      (abiSpec := fun dst => preKeyRecordSerializeDeserSpec γ pl dst recPtr dqRec pubBytes privBytes recId gid0 ma0 m0 paFloor saFloor rp1 rs1)
      (preFn := serPre) (postFn := serPost)
      hExt1 (by change cliKeygenStoresSave1_ccTable.lookup 2 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by dsimp only [serPre, aapcs64GprVals, preKeyRecordSerializeDeserSpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [serPost, aapcs64GprVals, preKeyRecordSerializeDeserSpec]; exact Entails.rfl)
      (fun dst => proto.pre_key_record_serialize_ok dst recPtr dqRec pubBytes privBytes recId gid0 ma0 m0 paFloor saFloor rp1 rs1)
  have hExt3 : Arm64ExtSound onExit ctx ext3 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 3) (nRets := 0)
      (abiSpec := fun p : BitVec 64 × BitVec 64 =>
        dirPutStringDeserSpec γ pl dirPtr pathPtr p.1 p.2 pathLen changed
          (decimalBytes id.toNat) ser gid0 ma0 m0 paFloor saFloor rp2 rs2)
      (preFn := putPre) (postFn := putPost)
      hExt2 (by change cliKeygenStoresSave1_ccTable.lookup 3 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by dsimp only [putPre, aapcs64GprVals, dirPutStringDeserSpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [putPost, aapcs64GprVals, dirPutStringDeserSpec]; exact Entails.rfl)
      (fun p => pool.dir_put_string_ok dirPtr pathPtr p.1 p.2 pathLen changed
        (decimalBytes id.toNat) ser gid0 ma0 m0 paFloor saFloor rp2 rs2)
  let abPred := FrameChunksAbLayout cliKeygenStoresSave1_hints.frameSize cliKeygenStoresSave1_hints.chunks
  let prog : MidProg := MidProg.add MidProg.empty 10
    { fn := cliKeygenStoresSave1_l2, cc := 0, abPred := abPred }
  have hLinked : Arm64ProgLinked onExit ctx prog ext3 stackOf .sysv :=
    (arm64ProgLinked_empty hExt3).add
      (by change cliKeygenStoresSave1_ccTable.lookup 0 = _; decide +kernel) fun envCtx hSa _ _ hCalls =>
      cliKeygenStoresSave1_lowerSoundWith onExit pl ctx envCtx (960 + 4960)
        (fun d => stackOf d.sym) hCode hVen
        (by intro d hd; simp only [cliKeygenStoresSave1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel)
        (by
          intro desc calleeCc sig spec hMem hCc hSig hCall
          simp only [cliKeygenStoresSave1_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 0 1 calleeCc sig spec hCc hSig hCall⟩
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 1 2 calleeCc sig spec hCc hSig hCall⟩
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 2 3 calleeCc sig spec hCc hSig hCall⟩
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_sym_zero]; exact hCalls 3 3 calleeCc sig spec hCc hSig hCall⟩)
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 4) (nRets := 0) hLinked
    (by change cliKeygenStoresSave1_ccTable.lookup 0 = _; decide +kernel)
    (by change cliKeygenStoresSave1_hints.frameSize + (960 + 4960) ≤ 1200 + 4960; decide +kernel)
    (fun xs => match xs with
      | [x0, x1, x2, x3] =>
        ⌜x0 = sretPtr ∧ x1 = dirPtr ∧ x2.truncate 32 = id ∧ x3 = recPtr ∧
          sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ changed.length ≤ 256 ∧
          pubBytes.length + privBytes.length + 32 ≤ 2 ^ 30 ∧
          opkSavePoolPhys pubBytes.length privBytes.length changed.length ≤ remPhys ∧
          opkSavePoolSlots6400 pubBytes.length privBytes.length changed.length ≤ remSlots6400⌝ ∗
        ptsToUninit sretPtr 48 ∗
        DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full changed ∗
        PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pubBytes privBytes recId ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      | _ => ⌜False⌝)
    (fun _ _ =>
      ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) ∗
      DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full
        (dirUpsert changed (decimalBytes id.toNat) ser) ∗
      PreKeyRecordOwn (MallocngBlock γ) recPtr dqRec pubBytes privBytes recId ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - opkSavePoolPhys pubBytes.length privBytes.length changed.length)
        (remSlots6400 - opkSavePoolSlots6400 pubBytes.length privBytes.length changed.length))
    (fun rb => by dsimp only [aapcs64GprVals, cliOneTimePreKeyFilesSaveDeserSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [aapcs64GprVals, cliOneTimePreKeyFilesSaveDeserSpec]; exact Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2, x3], _ =>
        dsimp only []
        refine pull_pure_2 fun ⟨hx0, hx1, hx2, hx3, hsret, hch, hlen, hphys, hslots⟩ => ?_
        subst hx0 hx1 hx3
        rw [show ptsToUninit x0 48 = (ptsToUninit x0 8 ∗ ptsToUninit (x0 + 8#64) 40) by
          rw [← AtomSep.ptsToUninit_add (addr := x0) (m := 8) (n := 40) (by omega)]]
        prog_materialize (x0 + 8#64)
        intro pad hpad
        prog_inline
        intro ab hAb
        prog_alloca_split (ab 0) into [8, 24, 16, 8, 8, 48]
        refine pull_pure_2 fun hAbBd => ?_
        have hAbBd' : (ab 0).toNat + 112 ≤ 2 ^ 64 := hAbBd
        have hA8Bd : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hA32Bd : (ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hA64Bd : (ab 0 + 64#64).toNat + 48 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hCall0 : ∀ dst, ext3.calls 0 1 (mkV4GprSpec 1 2 0 (decPre dst) (decPost dst)) := fun dst =>
          Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext0 0 1 _ dst))
        have hCall1 : ∀ dst, ext3.calls 1 2 (mkV4SretSpec 2 1 (serPre dst) (serPost dst)) := fun dst =>
          Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext1 1 2 _ dst)
        have hCall2 : ∀ p, ext3.calls 2 3 (mkV4GprSpec 3 3 0 (putPre p) (putPost p)) := fun p =>
          Arm64EnvCtx.withCallFam_self ext2 2 3 _ p
        prog_steps_block
        prog_ext_call! (hCall0 (ab 0 + 8#64)) => _
        · exact ⟨rfl, by simpa [trunc32_zext64] using hx2, hA8Bd,
            by unfold opkSavePoolPhys at hphys; omega,
            by unfold opkSavePoolSlots6400 at hslots; omega⟩
        prog_steps_block
        prog_ext_call! (hCall1 (ab 0 + 64#64)) => _
        · exact ⟨rfl, rfl, hA64Bd, hlen,
            by dsimp only [rp1]; unfold opkSavePoolPhys at hphys; unfold preKeySerPoolPhys; omega,
            by dsimp only [rs1]; unfold opkSavePoolSlots6400 at hslots; unfold preKeySerPoolSlots6400; omega⟩
        sep_rw [unpack_res_vec γ (ab 0 + 64#64) ser]
        refine pull_exists_l fun pad16 => pull_exists_l fun vCap => pull_exists_l fun vPtr => ?_
        rw [sepConj_assoc]
        refine AtomSep.pure_sepConj_elim_left fun ⟨hpad16, hvLe, hv63, hvNe, hvBd⟩ => ?_
        have hOff72 : ab 0 + 64#64 + 8#64 = ab 0 + 72#64 := by bv_omega
        have hOff88 : ab 0 + 64#64 + 24#64 = ab 0 + 88#64 := by bv_omega
        have hOff96 : ab 0 + 64#64 + 32#64 = ab 0 + 96#64 := by bv_omega
        rw [hOff72, hOff88, hOff96]
        prog_steps_block
        prog_branch_false
        prog_enter
        prog_steps_block
        have hPackVal : (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 (vPtr ++ BitVec.ofNat 64 vCap))) ∗
            ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 ser.length))) ∗
            (if vCap = 0 then emp else ptsTo vPtr .full ser ∗
              ptsToUninit (vPtr + BitVec.ofNat 64 ser.length) (vCap - ser.length) ∗
              MallocngBlock γ vPtr vCap)) ⊢
            RustVecU8Own (MallocngBlock γ) (ab 0 + 32#64) .full ser := by
          dsimp only [Val.encodeLE]
          change (ptsToU128 (ab 0 + 32#64) .full (vPtr ++ BitVec.ofNat 64 vCap) ∗
            ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 ser.length) ∗ _) ⊢ _
          rw [ptsToU128_pair64]
          have h48 : ab 0 + 32#64 + 16#64 = ab 0 + 48#64 := by bv_omega
          unfold RustVecU8Own
          refine Entails.trans ?_ (sepExists_intro _ vCap)
          refine Entails.trans ?_ (sepExists_intro _ vPtr)
          refine pure_sepConj_intro_left ⟨hA32Bd, hvLe, hv63, hvNe, hvBd⟩ ?_
          simp only [↓reduceIte]; rw [h48]; sep_perm
        sep_rw [hPackVal]
        prog_ext_call! (hCall2 (ab 0 + 8#64, ab 0 + 32#64)) => _
        · exact ⟨rfl, rfl, rfl, growReq_le_pow30 hch,
            by dsimp only [rp2, rp1]; simp only [opkSavePoolPhys, preKeySerPoolPhys] at hphys ⊢; omega,
            by dsimp only [rs2, rs1]; simp only [opkSavePoolSlots6400, preKeySerPoolSlots6400] at hslots ⊢; omega⟩
        prog_steps_block
        prog_enter
        prog_steps_block
        dsimp only [matchGprList]
        sep_rw [pack_ok_unit_result γ x0 hsret pad hpad]
        sep_rw [deserHeap0_mono γ pl (remPhys := rp2 - dirPutStringPoolPhys changed.length)
          (remPhys' := remPhys - opkSavePoolPhys pubBytes.length privBytes.length changed.length)
          (remSlots6400 := rs2 - dirPutStringPoolSlots6400 changed.length)
          (remSlots6400' := remSlots6400 - opkSavePoolSlots6400 pubBytes.length privBytes.length changed.length)
          (by dsimp only [rp2, rp1]; simp only [opkSavePoolPhys, preKeySerPoolPhys] at hphys ⊢; omega)
          (by dsimp only [rs2, rs1]; simp only [opkSavePoolSlots6400, preKeySerPoolSlots6400] at hslots ⊢; omega)]
        have hAb64 : (ptsToU64 (ab 0 + 64#64) .full resultOkNeg2Word ∗
            ptsToU128 (ab 0 + 72#64) .full (vPtr ++ BitVec.ofNat 64 vCap) ∗
            ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 ser.length) ∗
            ptsTo (ab 0 + 96#64) .full pad16) ⊢ |==> ptsToUninit (ab 0 + 64#64) 48 := by
          have h1 : ptsToU64 (ab 0 + 64#64) .full resultOkNeg2Word ⊢ |==> ptsToUninit (ab 0 + 64#64) 8 :=
            ProofLib.Arm64.V5.ptsToU64_to_uninit _ _
          have h2 : ptsToU128 (ab 0 + 72#64) .full (vPtr ++ BitVec.ofNat 64 vCap) ⊢ |==> ptsToUninit (ab 0 + 72#64) 16 := by
            rw [ptsToU128_pair64]
            refine Entails.trans (ProofLib.Arm64.V5.bupd_pair (ProofLib.Arm64.V5.ptsToU64_to_uninit _ _)
              (ProofLib.Arm64.V5.ptsToU64_to_uninit _ _)) (AtomSep.bupd_mono ?_)
            rw [show ptsToUninit (ab 0 + 72#64) 16 = (ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 72#64 + 8#64) 8) from
              AtomSep.ptsToUninit_add (addr := ab 0 + 72#64) (m := 8) (n := 8) (by decide)]
            exact Entails.rfl
          have h3 : ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 ser.length) ⊢ |==> ptsToUninit (ab 0 + 88#64) 8 :=
            ProofLib.Arm64.V5.ptsToU64_to_uninit _ _
          have h4 : ptsTo (ab 0 + 96#64) .full pad16 ⊢ |==> ptsToUninit (ab 0 + 96#64) 16 := by
            have h := ProofLib.V4.Tactics.bupd_reclaim_ptsTo (L := AtomSep.IPM.instIpmLogicAtomSep)
              (ab 0 + 96#64) pad16
            simpa [hpad16] using h
          refine Entails.trans (ProofLib.Arm64.V5.bupd_pair h1 (ProofLib.Arm64.V5.bupd_pair h2 (ProofLib.Arm64.V5.bupd_pair h3 h4))) ?_
          refine AtomSep.bupd_mono ?_
          have h12 : ptsToUninit (ab 0 + 64#64) 24 = (ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 16) := by
            simpa only [show ab 0 + 64#64 + 8#64 = ab 0 + 72#64 by bv_omega] using
              AtomSep.ptsToUninit_add (addr := ab 0 + 64#64) (m := 8) (n := 16) (by decide)
          have h34 : ptsToUninit (ab 0 + 88#64) 24 = (ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 16) := by
            simpa only [show ab 0 + 88#64 + 8#64 = ab 0 + 96#64 by bv_omega] using
              AtomSep.ptsToUninit_add (addr := ab 0 + 88#64) (m := 8) (n := 16) (by decide)
          have h1234 : ptsToUninit (ab 0 + 64#64) 48 = (ptsToUninit (ab 0 + 64#64) 24 ∗ ptsToUninit (ab 0 + 88#64) 24) := by
            simpa only [show ab 0 + 64#64 + 24#64 = ab 0 + 88#64 by bv_omega] using
              AtomSep.ptsToUninit_add (addr := ab 0 + 64#64) (m := 24) (n := 24) (by decide)
          rw [h1234, h12, h34]; sep_perm
        have hAbRec : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
            ptsToUninit (ab 0 + 32#64) 24 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 48) ⊢
            midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenStoresSave1_l2.allocas ab := by
          dsimp only [midAllocaRes, midAllocaResAux, cliKeygenStoresSave1_l2, AllocaSlot.size]
          refine pure_sepConj_intro_left hAbBd' ?_
          change _ ⊢ ptsToUninit (ab 0) 112 ∗ emp
          have h0_32 : ptsToUninit (ab 0) 32 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24) :=
            AtomSep.ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide)
          have h32_32 : ptsToUninit (ab 0 + 32#64) 32 = (ptsToUninit (ab 0 + 32#64) 24 ∗ ptsToUninit (ab 0 + 56#64) 8) := by
            simpa only [show ab 0 + 32#64 + 24#64 = ab 0 + 56#64 by bv_omega] using
              AtomSep.ptsToUninit_add (addr := ab 0 + 32#64) (m := 24) (n := 8) (by decide)
          have h0_64 : ptsToUninit (ab 0) 64 = (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32) :=
            AtomSep.ptsToUninit_add (addr := ab 0) (m := 32) (n := 32) (by decide)
          have h0_112 : ptsToUninit (ab 0) 112 = (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 48) :=
            AtomSep.ptsToUninit_add (addr := ab 0) (m := 64) (n := 48) (by decide)
          rw [h0_112, h0_64, h0_32, h32_32]; sep_perm
        refine Entails.trans (by sep_cancel : _ ⊢
            (ptsToU64 (ab 0 + 64#64) .full resultOkNeg2Word ∗
             ptsToU128 (ab 0 + 72#64) .full (vPtr ++ BitVec.ofNat 64 vCap) ∗
             ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 ser.length) ∗
             ptsTo (ab 0 + 96#64) .full pad16) ∗
            (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
             ptsToUninit (ab 0 + 32#64) 24 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
             ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) x0 .full (some ()) ∗
             DirOwn (MallocngBlock γ) x1 pathPtr pathLen .full (dirUpsert changed (decimalBytes id.toNat) ser) ∗
             PreKeyRecordOwn (MallocngBlock γ) x3 dqRec pubBytes privBytes recId ∗
             DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
               (remPhys - opkSavePoolPhys pubBytes.length privBytes.length changed.length)
               (remSlots6400 - opkSavePoolSlots6400 pubBytes.length privBytes.length changed.length))) ?_
        refine Entails.trans (ProofLib.Arm64.V5.bupd_pair hAb64 (AtomSep.bupd_intro _)) ?_
        refine AtomSep.bupd_mono ?_
        sep_rw [hAbRec]
        sep_perm)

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
        changed id recId pubBytes privBytes
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_opk_save]
  exact cli_opk_save_deser_atom_ok hplR hplK hctxK hrt pool proto sretPtr dirPtr pathPtr recPtr
    pathLen dqRec changed id recId pubBytes privBytes gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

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
  have hCode : ctx ⊢ CodeAtomLoaded cliKyberPreKeyFilesSaveOneTimeAtom pl :=
    Entails.trans hctxK (by unfold CliKeygenLoadedCtx; sep_cancel)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliKyberPreKeyFilesSaveOneTimeAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hplK.no_veneers _))
  let rp1 := remPhys - DECIMAL_POOL_PHYS
  let rs1 := remSlots6400 - DECIMAL_POOL_SLOTS6400
  let rp2 := rp1 - spkEncodeToVecPoolPhys rec
  let rs2 := rs1 - spkEncodeToVecPoolSlots6400 rec
  let symAddr : SymId → BitVec 64 := fun s =>
    match s with
    | 0 => pl.atomAddr cliDecimalAtom.id
    | 1 => pl.atomAddr cliSpkEncodeToVecAtom.id
    | 2 => pl.atomAddr cliDirPutStringAtom.id
    | 10 => pl.atomAddr cliKyberPreKeyFilesSaveOneTimeAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat := fun s =>
    match s with
    | 0 => 960 + 4960
    | 1 => 192 + 4960
    | 2 => 240 + 4960
    | 10 => cliKeygenStoresSave2_hints.frameSize + (960 + 4960)
    | _ => 0
  let decPre : BitVec 64 → List (BitVec 64) → SepProp := fun dst xs => match xs with
    | [x0, x1] =>
      ⌜x0 = dst ∧ x1.truncate 32 = id ∧ dst.toNat + 24 ≤ 2 ^ 64 ∧
        DECIMAL_POOL_PHYS ≤ remPhys ∧ DECIMAL_POOL_SLOTS6400 ≤ remSlots6400⌝ ∗
      ptsToUninit dst 24 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
    | _ => ⌜False⌝
  let decPost : BitVec 64 → List (BitVec 64) → List (BitVec 64) → SepProp := fun dst _ _ =>
    RustVecU8Own (MallocngBlock γ) dst .full (decimalBytes id.toNat) ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1
  let encPre : BitVec 64 → List (BitVec 64) → SepProp := fun dst xs => match xs with
    | [x0, x1] =>
      ⌜x0 = dst ∧ x1 = recPtr ∧ dst.toNat + 24 ≤ 2 ^ 64 ∧
        (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 30 ∧
        spkEncodeToVecPoolPhys rec ≤ rp1 ∧ spkEncodeToVecPoolSlots6400 rec ≤ rs1⌝ ∗
      ptsToUninit dst 24 ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1
    | _ => ⌜False⌝
  let encPost : BitVec 64 → List (BitVec 64) → List (BitVec 64) → SepProp := fun dst _ _ =>
    RustVecU8Own (MallocngBlock γ) dst .full (SignedPreKeyRecordStructure.encode rec) ∗
    SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp2 rs2
  let putPre : (BitVec 64 × BitVec 64) → List (BitVec 64) → SepProp := fun p xs => match xs with
    | [x0, x1, x2] =>
      ⌜x0 = kyberFilesPtr ∧ x1 = p.1 ∧ x2 = p.2 ∧
        48 * rawVecGrowOneCap changed.length ≤ 2 ^ 30 ∧
        dirPutStringPoolPhys changed.length ≤ rp2 ∧
        dirPutStringPoolSlots6400 changed.length ≤ rs2⌝ ∗
      DirOwn (MallocngBlock γ) kyberFilesPtr pathPtr pathLen .full changed ∗
      RustVecU8Own (MallocngBlock γ) p.1 .full (decimalBytes id.toNat) ∗
      RustVecU8Own (MallocngBlock γ) p.2 .full (SignedPreKeyRecordStructure.encode rec) ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp2 rs2
    | _ => ⌜False⌝
  let putPost : (BitVec 64 × BitVec 64) → List (BitVec 64) → List (BitVec 64) → SepProp := fun p _ _ =>
    DirOwn (MallocngBlock γ) kyberFilesPtr pathPtr pathLen .full
      (dirUpsert changed (decimalBytes id.toNat) (SignedPreKeyRecordStructure.encode rec)) ∗
    ptsToUninit p.1 24 ∗ ptsToUninit p.2 24 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (rp2 - dirPutStringPoolPhys changed.length)
      (rs2 - dirPutStringPoolSlots6400 changed.length)
  let ext0 := Arm64EnvCtx.empty symAddr cliKeygenStoresSave2_ccTable
  let ext1 := ext0.withCallFam 0 1 (fun x => mkV4GprSpec 1 2 0 (decPre x) (decPost x))
  let ext2 := ext1.withCallFam 1 1 (fun x => mkV4GprSpec 1 2 0 (encPre x) (encPost x))
  let ext3 := ext2.withCallFam 2 2 (fun x => mkV4GprSpec 2 3 0 (putPre x) (putPost x))
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty symAddr cliKeygenStoresSave2_ccTable stackOf
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 2) (nRets := 0)
      (abiSpec := fun dst => decimalDeserSpec γ pl dst id gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (preFn := decPre) (postFn := decPost)
      hExt0 (by change cliKeygenStoresSave2_ccTable.lookup 1 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by dsimp only [decPre, aapcs64GprVals, decimalDeserSpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [decPost, aapcs64GprVals, decimalDeserSpec]; exact Entails.rfl)
      (fun dst => pool.decimal_ok dst id gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 1) (ccId := 1) (nArgs := 2) (nRets := 0)
      (abiSpec := fun dst => cliSpkEncodeToVecDeserSpec γ pl dst recPtr dqRec rec gid0 ma0 m0 paFloor saFloor rp1 rs1)
      (preFn := encPre) (postFn := encPost)
      hExt1 (by change cliKeygenStoresSave2_ccTable.lookup 1 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by dsimp only [encPre, aapcs64GprVals, cliSpkEncodeToVecDeserSpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [encPost, aapcs64GprVals, cliSpkEncodeToVecDeserSpec]; exact Entails.rfl)
      (fun dst => hspkEnc dst recPtr dqRec rec gid0 ma0 m0 paFloor saFloor rp1 rs1)
  have hExt3 : Arm64ExtSound onExit ctx ext3 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 2) (nArgs := 3) (nRets := 0)
      (abiSpec := fun p : BitVec 64 × BitVec 64 =>
        dirPutStringDeserSpec γ pl kyberFilesPtr pathPtr p.1 p.2 pathLen changed
          (decimalBytes id.toNat) (SignedPreKeyRecordStructure.encode rec)
          gid0 ma0 m0 paFloor saFloor rp2 rs2)
      (preFn := putPre) (postFn := putPost)
      hExt2 (by change cliKeygenStoresSave2_ccTable.lookup 2 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by dsimp only [putPre, aapcs64GprVals, dirPutStringDeserSpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [putPost, aapcs64GprVals, dirPutStringDeserSpec]; exact Entails.rfl)
      (fun p => pool.dir_put_string_ok kyberFilesPtr pathPtr p.1 p.2 pathLen changed
        (decimalBytes id.toNat) (SignedPreKeyRecordStructure.encode rec)
        gid0 ma0 m0 paFloor saFloor rp2 rs2)
  let abPred := FrameChunksAbLayout cliKeygenStoresSave2_hints.frameSize cliKeygenStoresSave2_hints.chunks
  let prog : MidProg := MidProg.add MidProg.empty 10
    { fn := cliKeygenStoresSave2_l2, cc := 0, abPred := abPred }
  have hLinked : Arm64ProgLinked onExit ctx prog ext3 stackOf .sysv :=
    (arm64ProgLinked_empty hExt3).add
      (by change cliKeygenStoresSave2_ccTable.lookup 0 = _; decide +kernel) fun envCtx hSa _ _ hCalls =>
      cliKeygenStoresSave2_lowerSoundWith onExit pl ctx envCtx (960 + 4960)
        (fun d => stackOf d.sym) hCode hVen
        (by intro d hd; simp only [cliKeygenStoresSave2_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;> decide +kernel)
        (by
          intro desc calleeCc sig spec hMem hCc hSig hCall
          simp only [cliKeygenStoresSave2_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 0 1 calleeCc sig spec hCc hSig hCall⟩
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 1 1 calleeCc sig spec hCc hSig hCall⟩
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 2 2 calleeCc sig spec hCc hSig hCall⟩)
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 4) (nRets := 0) hLinked
    (by change cliKeygenStoresSave2_ccTable.lookup 0 = _; decide +kernel)
    (by change cliKeygenStoresSave2_hints.frameSize + (960 + 4960) ≤ 1200 + 4960; decide +kernel)
    (fun xs => match xs with
      | [x0, x1, x2, x3] =>
        ⌜x0 = sretPtr ∧ x1 = kyberFilesPtr ∧ x2.truncate 32 = id ∧ x3 = recPtr ∧
          sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ changed.length ≤ 256 ∧
          (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 30 ∧
          kpkSaveOtPoolPhys rec changed.length ≤ remPhys ∧
          kpkSaveOtPoolSlots6400 rec changed.length ≤ remSlots6400⌝ ∗
        ptsToUninit sretPtr 48 ∗
        DirOwn (MallocngBlock γ) kyberFilesPtr pathPtr pathLen .full changed ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      | _ => ⌜False⌝)
    (fun _ _ =>
      ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) ∗
      DirOwn (MallocngBlock γ) kyberFilesPtr pathPtr pathLen .full
        (dirUpsert changed (decimalBytes id.toNat) (SignedPreKeyRecordStructure.encode rec)) ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - kpkSaveOtPoolPhys rec changed.length)
        (remSlots6400 - kpkSaveOtPoolSlots6400 rec changed.length))
    (fun rb => by dsimp only [aapcs64GprVals, cliKyberPreKeyFilesSaveOneTimeDeserSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [aapcs64GprVals, cliKyberPreKeyFilesSaveOneTimeDeserSpec]; exact Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2, x3], _ =>
      dsimp only []
      refine pull_pure_2 fun ⟨hx0, hx1, hx2, hx3, hsret, hch, henc, hphys, hslots⟩ => ?_
      subst hx0 hx1 hx3
      rw [show ptsToUninit x0 48 = (ptsToUninit x0 8 ∗ ptsToUninit (x0 + 8#64) 40) by
        rw [← AtomSep.ptsToUninit_add (addr := x0) (m := 8) (n := 40) (by omega)]]
      prog_materialize (x0 + 8#64)
      intro pad hpad
      prog_inline
      intro ab hAb
      prog_alloca_split (ab 0) into [24, 24]
      refine pull_pure_2 fun hAbBd => ?_
      have hAbBd' : (ab 0).toNat + 48 ≤ 2 ^ 64 := hAbBd
      have hA0Bd : (ab 0).toNat + 24 ≤ 2 ^ 64 := by omega
      have hA1Bd : (ab 0 + 24#64).toNat + 24 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      prog_steps_block
      have hCall0 : ∀ dst, ext3.calls 0 1 (mkV4GprSpec 1 2 0 (decPre dst) (decPost dst)) := fun dst =>
        Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext0 0 1 _ dst))
      have hCall1 : ∀ dst, ext3.calls 1 1 (mkV4GprSpec 1 2 0 (encPre dst) (encPost dst)) := fun dst =>
        Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext1 1 1 _ dst)
      have hCall2 : ∀ p, ext3.calls 2 2 (mkV4GprSpec 2 3 0 (putPre p) (putPost p)) := fun p =>
        Arm64EnvCtx.withCallFam_self ext2 2 2 _ p
      prog_ext_call! (hCall0 (ab 0)) => _
      · exact ⟨rfl, by simpa [trunc32_zext64] using hx2, hA0Bd,
          by unfold kpkSaveOtPoolPhys at hphys; omega,
          by unfold kpkSaveOtPoolSlots6400 at hslots; omega⟩
      prog_steps_block
      prog_ext_call! (hCall1 (ab 0 + 24#64)) => _
      · exact ⟨rfl, rfl, hA1Bd, henc,
          by dsimp only [rp1]; unfold kpkSaveOtPoolPhys at hphys; omega,
          by dsimp only [rs1]; unfold kpkSaveOtPoolSlots6400 at hslots; omega⟩
      prog_steps_block
      prog_ext_call! (hCall2 (ab 0, ab 0 + 24#64)) => _
      · exact ⟨rfl, rfl, rfl, growReq_le_pow30 hch,
          by dsimp only [rp2, rp1]; unfold kpkSaveOtPoolPhys at hphys; omega,
          by dsimp only [rs2, rs1]; unfold kpkSaveOtPoolSlots6400 at hslots; omega⟩
      prog_steps_block
      dsimp only [matchGprList]
      sep_rw [pack_ok_unit_result γ x0 hsret pad hpad]
      sep_rw [deserHeap0_mono γ pl (remPhys := rp2 - dirPutStringPoolPhys changed.length)
        (remPhys' := remPhys - kpkSaveOtPoolPhys rec changed.length)
        (remSlots6400 := rs2 - dirPutStringPoolSlots6400 changed.length)
        (remSlots6400' := remSlots6400 - kpkSaveOtPoolSlots6400 rec changed.length)
        (by dsimp only [rp2, rp1]; unfold kpkSaveOtPoolPhys at hphys ⊢; omega)
        (by dsimp only [rs2, rs1]; unfold kpkSaveOtPoolSlots6400 at hslots ⊢; omega)]
      have hAbRec : (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 24) ⊢
          midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenStoresSave2_l2.allocas ab := by
        dsimp only [midAllocaRes, midAllocaResAux, cliKeygenStoresSave2_l2, AllocaSlot.size]
        refine pure_sepConj_intro_left hAbBd' ?_
        change _ ⊢ ptsToUninit (ab 0) 48 ∗ emp
        rw [← AtomSep.ptsToUninit_add (addr := ab 0) (m := 24) (n := 24) (by omega)]
        sep_perm
      sep_rw [hAbRec]
      exact Entails.trans (by sep_cancel) (AtomSep.bupd_intro _))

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

private theorem pack_string_one (γ : GName) (p newPtr : BitVec 64)
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hne : newPtr ≠ 0#64) (hbd : newPtr.toNat + 8 ≤ 2 ^ 64) :
    (ptsToU64 p .full 8#64 ∗ ptsToU64 (p + 8#64) .full newPtr ∗ ptsToU64 (p + 16#64) .full 1#64 ∗
     ptsTo newPtr .full [0x31#8] ∗ ptsToUninit (newPtr + 1#64) 7 ∗ MallocngBlock γ newPtr 8) ⊢
      RustVecU8Own (MallocngBlock γ) p .full (decimalBytes 1) := by
  rw [decimalBytes_one]
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 8)
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  refine pure_sepConj_intro_left ⟨hp24, by decide, by decide, hne, hbd⟩ ?_
  simp only [show (8 : Nat) ≠ 0 by decide, ↓reduceIte, List.length_singleton]
  change _ ⊢ ptsToU64 p .full 8#64 ∗ ptsToU64 (p + 8#64) .full newPtr ∗
    ptsToU64 (p + 16#64) .full 1#64 ∗ ptsTo newPtr .full [0x31#8] ∗
    ptsToUninit (newPtr + 1#64) 7 ∗ MallocngBlock γ newPtr 8
  sep_perm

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
  have hCode : ctx ⊢ CodeAtomLoaded cliKyberPreKeyFilesSaveLastResortAtom pl :=
    Entails.trans hctxK (by unfold CliKeygenLoadedCtx; sep_cancel)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliKyberPreKeyFilesSaveLastResortAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hplK.no_veneers _))
  let rp1 := remPhys - poolAllocPhys 8
  let rs1 := remSlots6400 - poolAllocSlots6400 8
  let rp2 := rp1 - spkEncodeToVecPoolPhys rec
  let rs2 := rs1 - spkEncodeToVecPoolSlots6400 rec
  let symAddr : SymId → BitVec 64 := fun s =>
    match s with
    | 0 => pl.atomAddr cliDoReserveAtom.id
    | 1 => pl.atomAddr cliSpkEncodeToVecAtom.id
    | 2 => pl.atomAddr cliDirPutStringAtom.id
    | 10 => pl.atomAddr cliKyberPreKeyFilesSaveLastResortAtom.id
    | _ => 0#64
  let stackOf : SymId → Nat := fun s =>
    match s with
    | 0 => 128 + 4880
    | 1 => 192 + 4960
    | 2 => 240 + 4960
    | 10 => cliKeygenStoresSave3_hints.frameSize + (240 + 4960)
    | _ => 0
  let resPre : BitVec 64 → List (BitVec 64) → SepProp := fun selfP xs => match xs with
    | [x0, x1, x2, x3, x4] =>
      ⌜x0 = selfP ∧ x1 = 0#64 ∧ x2 = 1#64 ∧ x3 = 1#64 ∧ x4 = 1#64 ∧
        selfP.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ 0 + 1 ∧ Nat.max 8 (0 + 1) ≤ 2 ^ 30 ∧
        poolAllocPhys (Nat.max 8 (0 + 1)) ≤ remPhys ∧
        poolAllocSlots6400 (Nat.max 8 (0 + 1)) ≤ remSlots6400⌝ ∗
      ptsToU64 selfP .full 0#64 ∗ ptsToU64 (selfP + 8#64) .full 1#64 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
    | _ => ⌜False⌝
  let resPost : BitVec 64 → List (BitVec 64) → List (BitVec 64) → SepProp := fun selfP _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat + 8 ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfP .full 8#64 ∗ ptsToU64 (selfP + 8#64) .full newPtr ∗
      ptsToUninit newPtr 8 ∗ MallocngBlock γ newPtr 8 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1
  let encPre : BitVec 64 → List (BitVec 64) → SepProp := fun dst xs => match xs with
    | [x0, x1] =>
      ⌜x0 = dst ∧ x1 = recPtr ∧ dst.toNat + 24 ≤ 2 ^ 64 ∧
        (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 30 ∧
        spkEncodeToVecPoolPhys rec ≤ rp1 ∧ spkEncodeToVecPoolSlots6400 rec ≤ rs1⌝ ∗
      ptsToUninit dst 24 ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp1 rs1
    | _ => ⌜False⌝
  let encPost : BitVec 64 → List (BitVec 64) → List (BitVec 64) → SepProp := fun dst _ _ =>
    RustVecU8Own (MallocngBlock γ) dst .full (SignedPreKeyRecordStructure.encode rec) ∗
    SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp2 rs2
  let putPre : (BitVec 64 × BitVec 64) → List (BitVec 64) → SepProp := fun p xs => match xs with
    | [x0, x1, x2] =>
      ⌜x0 = kyberFilesPtr + 40#64 ∧ x1 = p.1 ∧ x2 = p.2 ∧
        48 * rawVecGrowOneCap changed.length ≤ 2 ^ 30 ∧
        dirPutStringPoolPhys changed.length ≤ rp2 ∧
        dirPutStringPoolSlots6400 changed.length ≤ rs2⌝ ∗
      DirOwn (MallocngBlock γ) (kyberFilesPtr + 40#64) pathPtr pathLen .full changed ∗
      RustVecU8Own (MallocngBlock γ) p.1 .full (decimalBytes 1) ∗
      RustVecU8Own (MallocngBlock γ) p.2 .full (SignedPreKeyRecordStructure.encode rec) ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp2 rs2
    | _ => ⌜False⌝
  let putPost : (BitVec 64 × BitVec 64) → List (BitVec 64) → List (BitVec 64) → SepProp := fun p _ _ =>
    DirOwn (MallocngBlock γ) (kyberFilesPtr + 40#64) pathPtr pathLen .full
      (dirUpsert changed (decimalBytes 1) (SignedPreKeyRecordStructure.encode rec)) ∗
    ptsToUninit p.1 24 ∗ ptsToUninit p.2 24 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (rp2 - dirPutStringPoolPhys changed.length)
      (rs2 - dirPutStringPoolSlots6400 changed.length)
  let ext0 := Arm64EnvCtx.empty symAddr cliKeygenStoresSave3_ccTable
  let ext1 := ext0.withCallFam 0 1 (fun x => mkV4GprSpec 1 5 0 (resPre x) (resPost x))
  let ext2 := ext1.withCallFam 1 2 (fun x => mkV4GprSpec 2 2 0 (encPre x) (encPost x))
  let ext3 := ext2.withCallFam 2 3 (fun x => mkV4GprSpec 3 3 0 (putPre x) (putPost x))
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty symAddr cliKeygenStoresSave3_ccTable stackOf
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 5) (nRets := 0)
      (abiSpec := fun selfP => cliDoReserveFreshU8DeserSpec γ pl selfP 1#64 gid0 ma0 m0 paFloor saFloor 0 1 remPhys remSlots6400)
      (preFn := resPre) (postFn := resPost)
      hExt0 (by change cliKeygenStoresSave3_ccTable.lookup 1 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by dsimp only [resPre, aapcs64GprVals, cliDoReserveFreshU8DeserSpec]; exact Entails.rfl)
      (fun _ _ _ => by
        dsimp only [resPost, aapcs64GprVals, cliDoReserveFreshU8DeserSpec]
        refine AtomSep.sepExists_elim fun np => ?_
        refine AtomSep.pure_sepConj_elim_left fun ⟨hne, _, _, hbd⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ np)
        exact pure_sepConj_intro_left ⟨hne, hbd⟩ Entails.rfl)
      (fun selfP => pool.do_reserve_fresh_u8_ok selfP 1#64 gid0 ma0 m0 paFloor saFloor 0 1 remPhys remSlots6400)
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 0)
      (abiSpec := fun dst => cliSpkEncodeToVecDeserSpec γ pl dst recPtr dqRec rec gid0 ma0 m0 paFloor saFloor rp1 rs1)
      (preFn := encPre) (postFn := encPost)
      hExt1 (by change cliKeygenStoresSave3_ccTable.lookup 2 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by dsimp only [encPre, aapcs64GprVals, cliSpkEncodeToVecDeserSpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [encPost, aapcs64GprVals, cliSpkEncodeToVecDeserSpec]; exact Entails.rfl)
      (fun dst => hspkEnc dst recPtr dqRec rec gid0 ma0 m0 paFloor saFloor rp1 rs1)
  have hExt3 : Arm64ExtSound onExit ctx ext3 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 3) (nRets := 0)
      (abiSpec := fun p : BitVec 64 × BitVec 64 =>
        dirPutStringDeserSpec γ pl (kyberFilesPtr + 40#64) pathPtr p.1 p.2 pathLen changed
          (decimalBytes 1) (SignedPreKeyRecordStructure.encode rec)
          gid0 ma0 m0 paFloor saFloor rp2 rs2)
      (preFn := putPre) (postFn := putPost)
      hExt2 (by change cliKeygenStoresSave3_ccTable.lookup 3 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun _ rb => by dsimp only [putPre, aapcs64GprVals, dirPutStringDeserSpec]; exact Entails.rfl)
      (fun _ _ _ => by dsimp only [putPost, aapcs64GprVals, dirPutStringDeserSpec]; exact Entails.rfl)
      (fun p => pool.dir_put_string_ok (kyberFilesPtr + 40#64) pathPtr p.1 p.2 pathLen changed
        (decimalBytes 1) (SignedPreKeyRecordStructure.encode rec)
        gid0 ma0 m0 paFloor saFloor rp2 rs2)
  let abPred := FrameChunksAbLayout cliKeygenStoresSave3_hints.frameSize cliKeygenStoresSave3_hints.chunks
  let prog : MidProg := MidProg.add MidProg.empty 10
    { fn := cliKeygenStoresSave3_l2, cc := 0, abPred := abPred }
  have hLinked : Arm64ProgLinked onExit ctx prog ext3 stackOf .sysv :=
    (arm64ProgLinked_empty hExt3).add
      (by change cliKeygenStoresSave3_ccTable.lookup 0 = _; decide +kernel) fun envCtx hSa _ _ hCalls =>
      cliKeygenStoresSave3_lowerSoundWith onExit pl ctx envCtx (240 + 4960)
        (fun d => stackOf d.sym) hCode hVen
        (by intro d hd; simp only [cliKeygenStoresSave3_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;> decide +kernel)
        (by
          intro desc calleeCc sig spec hMem hCc hSig hCall
          simp only [cliKeygenStoresSave3_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 0 1 calleeCc sig spec hCc hSig hCall⟩
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 1 2 calleeCc sig spec hCc hSig hCall⟩
          · exact ⟨rfl, by dsimp only; rw [LinkPlacement.resolveTarget_atom_zero]; exact hCalls 2 3 calleeCc sig spec hCc hSig hCall⟩)
  exact abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 3) (nRets := 0) hLinked
    (by change cliKeygenStoresSave3_ccTable.lookup 0 = _; decide +kernel)
    (by change cliKeygenStoresSave3_hints.frameSize + (240 + 4960) ≤ 1200 + 4960; decide +kernel)
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = sretPtr ∧ x1 = kyberFilesPtr ∧ x2 = recPtr ∧
          sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ kyberFilesPtr.toNat + 80 ≤ 2 ^ 64 ∧
          changed.length ≤ 256 ∧
          (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 30 ∧
          kpkSaveLrPoolPhys rec changed.length ≤ remPhys ∧
          kpkSaveLrPoolSlots6400 rec changed.length ≤ remSlots6400⌝ ∗
        ptsToUninit sretPtr 48 ∗
        DirOwn (MallocngBlock γ) (kyberFilesPtr + 40#64) pathPtr pathLen .full changed ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      | _ => ⌜False⌝)
    (fun _ _ =>
      ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) sretPtr .full (some ()) ∗
      DirOwn (MallocngBlock γ) (kyberFilesPtr + 40#64) pathPtr pathLen .full
        (dirUpsert changed (decimalBytes 1) (SignedPreKeyRecordStructure.encode rec)) ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - kpkSaveLrPoolPhys rec changed.length)
        (remSlots6400 - kpkSaveLrPoolSlots6400 rec changed.length))
    (fun rb => by dsimp only [aapcs64GprVals, cliKyberPreKeyFilesSaveLastResortDeserSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [aapcs64GprVals, cliKyberPreKeyFilesSaveLastResortDeserSpec]; exact Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2], _ =>
      dsimp only []
      refine pull_pure_2 fun ⟨hx0, hx1, hx2, hsret, hkf, hch, henc, hphys, hslots⟩ => ?_
      subst hx0 hx1 hx2
      rw [show ptsToUninit x0 48 = (ptsToUninit x0 8 ∗ ptsToUninit (x0 + 8#64) 40) by
        rw [← AtomSep.ptsToUninit_add (addr := x0) (m := 8) (n := 40) (by omega)]]
      prog_materialize (x0 + 8#64)
      intro pad hpad
      prog_inline
      intro ab hAb
      prog_alloca_split (ab 0) into [24, 8, 8, 8]
      refine pull_pure_2 fun hAbBd => ?_
      have hAbBd' : (ab 0).toNat + 48 ≤ 2 ^ 64 := hAbBd
      have hA0Bd : (ab 0).toNat + 24 ≤ 2 ^ 64 := by omega
      have hA24Bd : (ab 0 + 24#64).toNat + 24 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hA24_16 : (ab 0 + 24#64).toNat + 16 ≤ 2 ^ 64 := by omega
      prog_steps_block
      have hCall0 : ∀ s, ext3.calls 0 1 (mkV4GprSpec 1 5 0 (resPre s) (resPost s)) := fun s =>
        Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext0 0 1 _ s))
      have hCall1 : ∀ dst, ext3.calls 1 2 (mkV4GprSpec 2 2 0 (encPre dst) (encPost dst)) := fun dst =>
        Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext1 1 2 _ dst)
      have hCall2 : ∀ p, ext3.calls 2 3 (mkV4GprSpec 3 3 0 (putPre p) (putPost p)) := fun p =>
        Arm64EnvCtx.withCallFam_self ext2 2 3 _ p
      have hOff32 : ab 0 + 24#64 + 8#64 = ab 0 + 32#64 := by bv_omega
      have hOff40 : ab 0 + 24#64 + 16#64 = ab 0 + 40#64 := by bv_omega
      rw [← hOff32]
      dsimp only [Val.encodeLE]
      change (ptsToU64 (ab 0 + 40#64) .full 0#64 ∗ ptsToU64 (ab 0 + 24#64 + 8#64) .full 1#64 ∗
        ptsToU64 (ab 0 + 24#64) .full 0#64 ∗ _) ⊢ _
      prog_ext_call! (hCall0 (ab 0 + 24#64)) => _
      · exact ⟨rfl, rfl, rfl, rfl, rfl, hA24_16, by decide, by decide,
          by unfold kpkSaveLrPoolPhys dirPutStrPoolPhys at hphys
             rw [show Nat.max 8 (0 + 1) = 8 by decide, poolAllocPhys_eight_eq_one]; omega,
          by unfold kpkSaveLrPoolSlots6400 dirPutStrPoolSlots6400 at hslots
             rw [show Nat.max 8 (0 + 1) = 8 by decide, poolAllocSlots6400_eight_eq_one]; omega⟩
      refine pull_exists_l fun newPtr => ?_
      rw [sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hnpNe, hnpBd⟩ => ?_
      rw [show ptsToUninit newPtr 8 = (ptsToUninit newPtr 1 ∗ ptsToUninit (newPtr + 1#64) 7) by
        rw [← AtomSep.ptsToUninit_add (addr := newPtr) (m := 1) (n := 7) (by omega)]]
      rw [hOff32]
      prog_steps_block
      prog_ext_call! (hCall1 (ab 0)) => _
      · exact ⟨rfl, rfl, hA0Bd, henc,
          by dsimp only [rp1]; unfold kpkSaveLrPoolPhys dirPutStrPoolPhys at hphys
             rw [poolAllocPhys_eight_eq_one]; omega,
          by dsimp only [rs1]; unfold kpkSaveLrPoolSlots6400 dirPutStrPoolSlots6400 at hslots
             rw [poolAllocSlots6400_eight_eq_one]; omega⟩
      dsimp only [Val.encodeLE]
      change (_ ∗ ptsTo newPtr .full [0x31#8] ∗ ptsToU64 (ab 0 + 40#64) .full 1#64 ∗ _) ⊢ _
      rw [← hOff32, ← hOff40]
      sep_rw [pack_string_one γ (ab 0 + 24#64) newPtr hA24Bd hnpNe hnpBd]
      prog_steps_block
      prog_ext_call! (hCall2 (ab 0 + 24#64, ab 0)) => _
      · exact ⟨rfl, rfl, rfl, growReq_le_pow30 hch,
          by dsimp only [rp2, rp1]; unfold kpkSaveLrPoolPhys dirPutStrPoolPhys at hphys
             rw [poolAllocPhys_eight_eq_one]; omega,
          by dsimp only [rs2, rs1]; unfold kpkSaveLrPoolSlots6400 dirPutStrPoolSlots6400 at hslots
             rw [poolAllocSlots6400_eight_eq_one]; omega⟩
      prog_steps_block
      dsimp only [matchGprList]
      sep_rw [pack_ok_unit_result γ x0 hsret pad hpad]
      sep_rw [deserHeap0_mono γ pl (remPhys := rp2 - dirPutStringPoolPhys changed.length)
        (remPhys' := remPhys - kpkSaveLrPoolPhys rec changed.length)
        (remSlots6400 := rs2 - dirPutStringPoolSlots6400 changed.length)
        (remSlots6400' := remSlots6400 - kpkSaveLrPoolSlots6400 rec changed.length)
        (by dsimp only [rp2, rp1]; unfold kpkSaveLrPoolPhys dirPutStrPoolPhys at hphys ⊢
            rw [poolAllocPhys_eight_eq_one]; omega)
        (by dsimp only [rs2, rs1]; unfold kpkSaveLrPoolSlots6400 dirPutStrPoolSlots6400 at hslots ⊢
            rw [poolAllocSlots6400_eight_eq_one]; omega)]
      have hAbRec : (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 24) ⊢
          midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenStoresSave3_l2.allocas ab := by
        dsimp only [midAllocaRes, midAllocaResAux, cliKeygenStoresSave3_l2, AllocaSlot.size]
        refine pure_sepConj_intro_left hAbBd' ?_
        change _ ⊢ ptsToUninit (ab 0) 48 ∗ emp
        rw [← AtomSep.ptsToUninit_add (addr := ab 0) (m := 24) (n := 24) (by omega)]
        sep_perm
      sep_rw [hAbRec]
      exact Entails.trans (by sep_cancel) (AtomSep.bupd_intro _))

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
    kyberFilesPtr pathPtr recPtr pathLen dqRec changed rec gid0 ma0 m0 paFloor saFloor remPhys
    remSlots6400

end LibsignalBinary.Proofs.Cli.KeygenStoresSave
