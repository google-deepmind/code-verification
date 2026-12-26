/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.InitApiDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5InitApiInnerDecomp

/-!
# SPQR v1.6.0 Machine-Code Proof of `spqr::init_inner` (`InitApiInner`)

Verifies `spqrInitInnerAtom` (`spqr::init_inner`) against `spqrInitInnerSpec` across `.v0` and
`.v1` (`Direction.a2b` and `Direction.b2a`, empty and non-empty `authKey`) in
([LibsignalBinary](../../../README.md)) using ProofLib V5 (`MidProg` Tier 0).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.InitApiInner

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsToUninit_add sepConj_assoc emp_sepConj sepConj_emp
  sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (FnSpecAt CallSpec CallSig fnSpecAt_of_abiCallOk)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Version Direction Authenticator SortedSetPt
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMemcpySym spqrStatesIntoPbSym AuthenticatorOwn PolyDecoderOwn SpqrByteVecOwn
  reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus3Word OptPqRatchetInnerPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_authenticatorOwn ptsToUninit_split2
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedKeysUnsampledOwn UnchunkedNoHeaderReceivedOwn StatesOwn statesIntoPbSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrInitInnerAtom initInnerPbVal spqrInitInnerSpec
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  authNewAtom SimdD8To15Eq SpqrInitApiPlacement SpqrInitApiDeps authNewSpec
  optAllocPhysCost optAllocSlotsCost initInnerInitState
  initInnerPhysNeed initInnerSlotsNeed initInnerStackNeed
  initInnerPbVal_v1 req_le_max_of_phys_avail
  ptsToU64_pair_eq pack_cloned_byteVec sp_off_props ofNat64_ne_zero_of_pos
  ptsTo_48_split_add pack_b2a_decoder
)
open ProofLib.V4 (
  SymId CallConvId CallConv V4CallSpec Val AllocaId
  wpOps wpTerm wpBlockTerm
)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64AtomCalleeDesc Arm64AbiLowerSoundTermNoTpidrWith
  FrameChunksAbLayoutMin arm64V4Arch aapcs64CallConv aapcs64Sret callConvToCallSig?
  AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_minSp_liveVeneers
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg wpProgCall midAllocaRes)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked mkV4SretSpec aapcs64GprVals
  arm64ExtSound_empty arm64ExtSound_withCall arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_sret_bupd
)
open GeneratedLean.VDec.SpqrV5InitApiInnerDecomp (
  spqrInitApiInner_cc spqrInitApiInner_ccTable spqrInitApiInner_hints
  spqrInitApiInner_l1 spqrInitApiInner_l2 spqrInitApiInner_atom_ok
)

public theorem split_uninit_zero (b o2 : BitVec 64) (n1 n2 m : Nat)
    (hn : n1 + n2 = m := by rfl)
    (ho : BitVec.ofNat 64 n1 = o2 := by rfl)
    (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    ptsToUninit b m = (ptsToUninit b n1 ∗ ptsToUninit (b + o2) n2) := by
  subst hn ho
  exact ptsToUninit_add h64

public theorem split_uninit_off (b o o2 : BitVec 64) (n1 n2 m : Nat)
    (hn : n1 + n2 = m := by rfl)
    (ho : o + BitVec.ofNat 64 n1 = o2 := by decide)
    (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    ptsToUninit (b + o) m =
      (ptsToUninit (b + o) n1 ∗ ptsToUninit (b + o2) n2) := by
  subst hn ho
  rw [ptsToUninit_add h64, BitVec.add_assoc]

public theorem simd_step1 (rb : MachineRegs) {a b : MachineRegs}
    (hcs : CalleeSavedPreserved a b)
    (h8 : a.simd.v8 = rb.simd.v8 := by rfl) (h9 : a.simd.v9 = rb.simd.v9 := by rfl)
    (h10 : a.simd.v10 = rb.simd.v10 := by rfl) (h11 : a.simd.v11 = rb.simd.v11 := by rfl)
    (h12 : a.simd.v12 = rb.simd.v12 := by rfl) (h13 : a.simd.v13 = rb.simd.v13 := by rfl)
    (h14 : a.simd.v14 = rb.simd.v14 := by rfl) (h15 : a.simd.v15 = rb.simd.v15 := by rfl) :
    SimdD8To15Eq rb b :=
  { d8_eq := by rw [hcs.d8_eq, h8], d9_eq := by rw [hcs.d9_eq, h9]
    d10_eq := by rw [hcs.d10_eq, h10], d11_eq := by rw [hcs.d11_eq, h11]
    d12_eq := by rw [hcs.d12_eq, h12], d13_eq := by rw [hcs.d13_eq, h13]
    d14_eq := by rw [hcs.d14_eq, h14], d15_eq := by rw [hcs.d15_eq, h15] }

public theorem simd_stepN {rb prev a b : MachineRegs}
    (hcs : CalleeSavedPreserved a b) (hp : SimdD8To15Eq rb prev)
    (h8 : a.simd.v8 = prev.simd.v8 := by rfl) (h9 : a.simd.v9 = prev.simd.v9 := by rfl)
    (h10 : a.simd.v10 = prev.simd.v10 := by rfl) (h11 : a.simd.v11 = prev.simd.v11 := by rfl)
    (h12 : a.simd.v12 = prev.simd.v12 := by rfl) (h13 : a.simd.v13 = prev.simd.v13 := by rfl)
    (h14 : a.simd.v14 = prev.simd.v14 := by rfl) (h15 : a.simd.v15 = prev.simd.v15 := by rfl) :
    SimdD8To15Eq rb b :=
  { d8_eq := by rw [hcs.d8_eq, h8, hp.d8_eq], d9_eq := by rw [hcs.d9_eq, h9, hp.d9_eq]
    d10_eq := by rw [hcs.d10_eq, h10, hp.d10_eq], d11_eq := by rw [hcs.d11_eq, h11, hp.d11_eq]
    d12_eq := by rw [hcs.d12_eq, h12, hp.d12_eq], d13_eq := by rw [hcs.d13_eq, h13, hp.d13_eq]
    d14_eq := by rw [hcs.d14_eq, h14, hp.d14_eq], d15_eq := by rw [hcs.d15_eq, h15, hp.d15_eq] }

public theorem reaches_unpack_budget_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Nat → Nat → Prop} {Body : Nat → Nat → SepProp}
    {post : BitVec 64 → SepProp}
    (hk : ∀ pa sa : Nat, P pa sa →
      Reaches onExit pc (A ∗ B ∗ C ∗ Body pa sa ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ pa sa : Nat, ⌜P pa sa⌝ ∗ Body pa sa) ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ (∃ₛ pa : Nat, (∃ₛ sa : Nat, ⌜P pa sa⌝ ∗ Body pa sa)) ∗ (A ∗ B ∗ C ∗ rest)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro pa
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜P pa sa⌝ ∗ (A ∗ B ∗ C ∗ Body pa sa ∗ rest)) ?_
  exact Reaches.pure_left (hk pa sa)

public theorem reaches_unpack_drop_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Nat → Prop} {Body : Nat → SepProp}
    {post : BitVec 64 → SepProp}
    (hk : ∀ pa : Nat, P pa →
      Reaches onExit pc (A ∗ B ∗ C ∗ Body pa ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ pa : Nat, ⌜P pa⌝ ∗ Body pa) ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ (∃ₛ pa : Nat, ⌜P pa⌝ ∗ Body pa) ∗ (A ∗ B ∗ C ∗ rest)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro pa
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜P pa⌝ ∗ (A ∗ B ∗ C ∗ Body pa ∗ rest)) ?_
  exact Reaches.pure_left (hk pa)

public theorem reaches_drop_pure_6 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜P⌝ ∗ rest) post := by
  refine Reaches.mono_pre ?_ hk
  sep_cancel

/-! ### V5 Program Setup & External Specifications -/

theorem initInner_liveVeneers (pl : LinkPlacement) (hpl : SpqrInitApiPlacement pl) :
    AtomSep.emp ⊢ AtomLiveVeneersLoaded spqrInitInnerAtom spqrInitApiInner_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr _ hlive => ?_
  have hchk : spqrInitInnerAtom.relocs.all (fun s =>
      s.offset == 48 || s.offset == 60 || s.offset == 80 || s.offset == 128 || s.offset == 140 ||
      s.offset == 160 || s.offset == 192 || s.offset == 364 || s.offset == 412 || s.offset == 444) = true := by
    decide
  have hall : r.offset = 48 ∨ r.offset = 60 ∨ r.offset = 80 ∨ r.offset = 128 ∨ r.offset = 140 ∨
      r.offset = 160 ∨ r.offset = 192 ∨ r.offset = 364 ∨ r.offset = 412 ∨ r.offset = 444 := by
    simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using List.all_eq_true.mp hchk r hr
  rcases hall with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hlive ⊢
  · exact hpl.ven_ii_shim1
  · exact hpl.ven_ii_alloc1
  · exact hpl.ven_ii_memcpy1
  · exact hpl.ven_ii_shim2
  · exact hpl.ven_ii_alloc2
  · exact hpl.ven_ii_memcpy2
  · exact hpl.ven_ii_auth1
  · exact hpl.ven_ii_auth2
  · exact hpl.ven_ii_into_pb
  · simp [ProofLib.Arm64.V4.isLiveAtomOffset, spqrInitApiInner_hints] at hlive

def initInnerSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | 2 => pl.symAddr extMemcpySym
  | 3 => pl.atomAddr authNewAtom.id
  | 4 => pl.symAddr spqrStatesIntoPbSym
  | _ => pl.atomAddr spqrInitInnerAtom.id

def initInnerStackOf (allocSN authNewSN intoPbSN : Nat) : SymId → Nat
  | 0 => 0
  | 1 => allocSN
  | 2 => 0
  | 3 => authNewSN
  | 4 => intoPbSN
  | _ => initInnerStackNeed allocSN authNewSN intoPbSN

abbrev shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 1 0 0 (fun _ => AtomSep.emp) (fun _ _ => AtomSep.emp)

abbrev allocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1
    (fun xs =>
      let req := (xs.getD 0 0#64).toNat; let align := (xs.getD 1 0#64).toNat
      ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
        mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail)
    (fun xs rs =>
      let req := (xs.getD 0 0#64).toNat; let ptr := rs.getD 0 0#64
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ Arm64.USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗ block ptr req ∗
      heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req))

abbrev memcpyV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 1
    (fun xs =>
      let dst := xs.getD 0 0#64; let src := xs.getD 1 0#64; let len := (xs.getD 2 0#64).toNat
      ⌜srcBs.length = len ∧ dst.toNat + len ≤ 2 ^ 64 ∧ src.toNat + len ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst len ∗ ptsTo src dq srcBs)
    (fun xs rs =>
      ptsTo (xs.getD 0 0#64) .full srcBs ∗ ptsTo (xs.getD 1 0#64) dq srcBs ∗
      ⌜rs.getD 0 0#64 = xs.getD 0 0#64⌝)

abbrev authNewV4Spec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rootKey : List (BitVec 8)) (pa0 sa0 physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 2 0
    (fun xs =>
      let outPtr := xs.getD 0 0#64; let vecPtr := xs.getD 1 0#64
      ⌜outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 48 ≤ 2 ^ 64 ∧
        vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        rootKey.length < 2 ^ 62 ∧ physNeed ≤ pa0 ∧ slotsNeed ≤ sa0⌝ ∗
      ptsToUninit outPtr 48 ∗ SpqrByteVecOwn block vecPtr .full rootKey ∗ heap pa0 sa0)
    (fun xs _ =>
      ∃ₛ pa1 sa1 : Nat,
        ⌜pa0 - physNeed ≤ pa1 ∧ sa0 - slotsNeed ≤ sa1⌝ ∗
        AuthenticatorOwn block (xs.getD 0 0#64) .full (Authenticator.new F rootKey 1#64) ∗
        ptsToUninit (xs.getD 1 0#64) 24 ∗ heap pa1 sa1)

abbrev intoPbV4Spec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (d : Direction) (authKey : List (BitVec 8))
    (physAvail slotsAvail authNewPhys intoPbPhys authNewSlots intoPbSlots : Nat) : V4CallSpec SepProp :=
  let st := initInnerInitState F d authKey
  let optP := optAllocPhysCost authKey.length; let optS := optAllocSlotsCost authKey.length
  mkV4SretSpec 5 1
    (fun sretPtr xs =>
      let selfPtr := xs.getD 0 0#64
      ∃ₛ pa1 sa1 : Nat,
        ⌜selfPtr.toNat + 928 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
          sretPtr.toNat + 224 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
          physAvail - (optP + authNewPhys) ≤ pa1 ∧ slotsAvail - (optS + authNewSlots) ≤ sa1 ∧
          intoPbPhys ≤ pa1 ∧ intoPbSlots ≤ sa1⌝ ∗
        ptsToUninit sretPtr 224 ∗ StatesOwn block selfPtr .full st ∗ heap pa1 sa1)
    (fun sretPtr xs =>
      ∃ₛ pa2 sa2 : Nat,
        ⌜physAvail - (optP + authNewPhys + intoPbPhys) ≤ pa2 ∧
          slotsAvail - (optS + authNewSlots + intoPbSlots) ≤ sa2⌝ ∗
        V1StatePBOwn block sretPtr .full st.into_pb ∗
        ptsToUninit (xs.getD 0 0#64) 928 ∗ heap pa2 sa2)

def initInnerExt (F : ShaCompress) {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl) (deps : SpqrInitApiDeps F onExit pl ctx m)
    (dqKey : Dfrac) (d : Direction) (authKey : List (BitVec 8))
    (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  let pa0 := physAvail - optAllocPhysCost authKey.length
  let sa0 := slotsAvail - optAllocSlotsCost authKey.length
  (((((Arm64EnvCtx.empty (initInnerSymAddr pl) spqrInitApiInner_ccTable)
    |>.withCall 0 1 shimV4Spec)
    |>.withCall 1 2 (allocV4Spec m.Heap m.Block physAvail slotsAvail))
    |>.withCall 2 3 (memcpyV4Spec dqKey authKey))
    |>.withCall 3 4 (authNewV4Spec F m.Heap m.Block
        authKey pa0 sa0 (deps.authNewPhys authKey) (deps.authNewSlots authKey)))
    |>.withCall 4 5 (intoPbV4Spec F m.Heap m.Block d authKey physAvail slotsAvail
        (deps.authNewPhys authKey) (deps.intoPbPhys (initInnerInitState F d authKey))
        (deps.authNewSlots authKey) (deps.intoPbSlots (initInnerInitState F d authKey)))

def initInnerProg (allocSN authNewSN intoPbSN : Nat) : MidProg :=
  MidProg.add MidProg.empty 5
    { fn := spqrInitApiInner_l2
      cc := 0
      abPred := FrameChunksAbLayoutMin (initInnerStackNeed allocSN authNewSN intoPbSN)
        spqrInitApiInner_hints.frameSize spqrInitApiInner_hints.chunks }

/-- Stack-frame arithmetic facts for `ab 0 = sp0 - 0x410`. -/
structure FrameProps (ab : AllocaId → BitVec 64) where
  bnd410 : (ab 0).toNat + 0x410 ≤ 2 ^ 64
  ab8_nz : ab 0 + 8#64 ≠ 0#64
  ab8_al : (ab 0 + 8#64).toNat % 8 = 0
  ab8_bnd24 : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64
  ab8_bnd3a0 : (ab 0 + 8#64).toNat + 928 ≤ 2 ^ 64
  ab3a8_nz : ab 0 + 0x3a8#64 ≠ 0#64
  ab3a8_al : (ab 0 + 0x3a8#64).toNat % 8 = 0
  ab3a8_bnd : (ab 0 + 0x3a8#64).toNat + 48 ≤ 2 ^ 64

theorem ptsTo_48_split_off (b o o16 o32 : BitVec 64) {bs : List (BitVec 8)}
    (h : bs.length = 48)
    (h16 : o + 16#64 = o16 := by decide) (h32 : o + 32#64 = o32 := by decide) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (b + o16) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (b + o32) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  subst h16 h32
  exact ptsTo_48_split_add b o h

theorem ptsToU64_of_leBytes128_01 (p : BitVec 64) :
    ptsTo p .full (leBytes128 0x00000000000000010000000000000000#128) =
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64) := by
  have heq : leBytes128 0x00000000000000010000000000000000#128 = leBytes64 0#64 ++ leBytes64 1#64 := rfl
  rw [heq, ptsToU64_pair_eq]

theorem leBytes128_0_0 : leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := rfl
theorem leBytes128_1_0 : leBytes128 1#128 = leBytes64 1#64 ++ leBytes64 0#64 := rfl
theorem leBytes128_2_0 : leBytes128 2#128 = leBytes64 2#64 ++ leBytes64 0#64 := rfl
theorem leBytes128_0_2 :
    leBytes128 0x00000000000000020000000000000000#128 = leBytes64 0#64 ++ leBytes64 2#64 := rfl
theorem leBytes128_0_48 :
    leBytes128 0x00000000000000300000000000000000#128 = leBytes64 0#64 ++ leBytes64 48#64 := rfl

theorem wpOps_call_materialize {P : MidProg} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {R : SepProp} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢
        wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
          .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    (ptsToUninit addr len ∗ R) ⊢
      wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  (ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall P ext cfg ab (fun o _ => onExit o)
    sym cc argVars rest env k).elim_uninit addr len R h

theorem bv64_and_one_eq_zero_iff (x : BitVec 64) :
    ((x &&& 1#64) == 0#64) = ((BitVec.truncate 32 x &&& 1#32) == 0#32) := by
  have h1 : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and]; exact Nat.and_one_is_mod x.toNat
  have h2 : (BitVec.truncate 32 x &&& 1#32).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    change (x.toNat % 2 ^ 32) &&& 1 = x.toNat % 2
    rw [Nat.and_one_is_mod]; omega
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← BitVec.toNat_inj, h1, h2]; rfl

theorem stackBelow_false_of_gt {sp : BitVec 64} {n : Nat}
    (hsp : sp.toNat % 16 = 0) (hgt : 18446744073709551600 < n) :
    StackBelow sp n ⊢ ⌜False⌝ := by
  dsimp only [StackBelow, AtomSep.StackBelowG]
  have hlt : sp.toNat < n := by have := sp.isLt; omega
  exact AtomSep.pure_sepConj_elim_left fun hle => by omega

abbrev initInnerRetPost (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (x0 x3 : BitVec 64) (dqKey : Dfrac) (v : Version) (d : Direction)
    (authKey : List (BitVec 8)) (extraPre : SepProp)
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (ab : AllocaId → BitVec 64) (rets : List Val) : SepProp :=
  |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrInitApiInner_l2.allocas ab ∗
    ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        OptPqRatchetInnerPBOwn block x0 .full (initInnerPbVal F K v d authKey) ∗
        ptsTo x3 dqKey authKey ∗ heap physAfter slotsAfter ∗ extraPre)

section InitInnerProof

variable (F : ShaCompress) {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} (m : MallocngIface onExit pl) (deps : SpqrInitApiDeps F onExit pl ctx m)

theorem ext_shim (dqKey : Dfrac) (d : Direction) (authKey : List (BitVec 8)) (pa sa : Nat) :
    (initInnerExt F m deps dqKey d authKey pa sa).calls 0 1 shimV4Spec := by
  unfold initInnerExt
  repeat first | exact ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _ | apply ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev

theorem ext_alloc (dqKey : Dfrac) (d : Direction) (authKey : List (BitVec 8)) (pa sa : Nat) :
    (initInnerExt F m deps dqKey d authKey pa sa).calls 1 2 (allocV4Spec m.Heap m.Block pa sa) := by
  unfold initInnerExt
  repeat first | exact ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _ | apply ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev

theorem ext_memcpy (dqKey : Dfrac) (d : Direction) (authKey : List (BitVec 8)) (pa sa : Nat) :
    (initInnerExt F m deps dqKey d authKey pa sa).calls 2 3 (memcpyV4Spec dqKey authKey) := by
  unfold initInnerExt
  repeat first | exact ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _ | apply ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev

theorem ext_authNew (dqKey : Dfrac) (d : Direction) (authKey : List (BitVec 8)) (pa sa : Nat) :
    (initInnerExt F m deps dqKey d authKey pa sa).calls 3 4
      (authNewV4Spec F m.Heap m.Block authKey
        (pa - optAllocPhysCost authKey.length) (sa - optAllocSlotsCost authKey.length)
        (deps.authNewPhys authKey) (deps.authNewSlots authKey)) := by
  unfold initInnerExt
  exact ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)

theorem ext_intoPb (dqKey : Dfrac) (d : Direction) (authKey : List (BitVec 8)) (pa sa : Nat) :
    (initInnerExt F m deps dqKey d authKey pa sa).calls 4 5
      (intoPbV4Spec F m.Heap m.Block d authKey pa sa
        (deps.authNewPhys authKey) (deps.intoPbPhys (initInnerInitState F d authKey))
        (deps.authNewSlots authKey) (deps.intoPbSlots (initInnerInitState F d authKey))) := by
  unfold initInnerExt; exact ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _

theorem authNew_fnSpecAt [SepPersistent ctx] (authKey : List (BitVec 8)) (pa0 sa0 : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr authNewAtom.id)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 2 0 deps.authNewSN .sysv)
        (authNewV4Spec F m.Heap m.Block
          authKey pa0 sa0 (deps.authNewPhys authKey) (deps.authNewSlots authKey))) := by
  apply fnSpecAt_of_abiCallOk; apply AbiCallOk.of_exact_stack; intro rb hsp
  have ht2 : List.take 2 (List.finRange 8) = [0, 1] := by decide
  have ht0 : List.take 0 (List.finRange 8) = [] := by decide
  simp only [CallSpec.toAbiSpec, ProofLib.Arm64.V4.V4CallSpec.toCallSpec, authNewV4Spec, mkV4GprSpec,
    CallSig.c, CallSig.readArgs, CallSig.readRets, AtomSep.ABI.V2.RegLoc.gprs, ht2, ht0, List.map,
    AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8, ProofLib.Arm64.V4.abiValToValExact,
    ProofLib.Arm64.V4.Bridges.matchGprList, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  refine reaches_pull_pure_4 fun ⟨h1, h2, h3, h4, h5, h6, hrest⟩ => ?_
  have hok := deps.auth_new_ok rb.x0 rb.x1 authKey pa0 sa0 h1 h2 h3 h4 h5 h6
    rb deps.authNewSN hsp (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hok)
  · dsimp only [authNewSpec]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨rfl, rfl, h1, h2, h3, h4, h5, h6, hrest⟩ Entails.rfl))))
    sep_cancel
  · intro _; dsimp only [authNewSpec]
    exact sepConj_mono_right _ (AtomSep.sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ Entails.rfl)))

theorem intoPb_fnSpecAt [SepPersistent ctx]
    (d : Direction) (authKey : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr spqrStatesIntoPbSym)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (ProofLib.Arm64.V4.aapcs64SretCallSig 1 deps.intoPbSN .sysv)
        (intoPbV4Spec F m.Heap m.Block d authKey physAvail slotsAvail
          (deps.authNewPhys authKey) (deps.intoPbPhys (initInnerInitState F d authKey))
          (deps.authNewSlots authKey) (deps.intoPbSlots (initInnerInitState F d authKey)))) := by
  apply fnSpecAt_of_abiCallOk; apply AbiCallOk.of_exact_stack; intro rb hsp
  have ht1 : List.take 1 (List.finRange 8) = [0] := by decide
  simp only [CallSpec.toAbiSpec, ProofLib.Arm64.V4.V4CallSpec.toCallSpec, intoPbV4Spec, mkV4SretSpec,
    mkV4GprSpec, ProofLib.Arm64.V4.aapcs64SretCallSig, CallSig.readArgs, CallSig.readRets,
    AtomSep.ABI.V2.RegLoc.gprs, ht1, List.map, List.cons_append, List.nil_append,
    AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8, ProofLib.Arm64.V4.abiValToValExact,
    ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, List.reverseAux,
    List.getD, List.getElem?_cons_zero, Option.getD_some]
  rw [← sepConj_emp (ctx ∗ regsOwn rb ∗ StackBelow rb.sp deps.intoPbSN ∗ _),
      sepConj_assoc, sepConj_assoc, sepConj_assoc]
  refine reaches_unpack_budget_4th fun pa1 sa1
    ⟨hself_bnd, hself_al, hsret_bnd, hsret_al, hpa1, hsa1, hp_pb, hs_pb⟩ => ?_
  have hok := deps.states_into_pb_ok rb.x0 rb.x8 (initInnerInitState F d authKey) pa1 sa1
    hself_bnd hself_al hsret_bnd hsret_al rb deps.intoPbSN hsp (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hok)
  · dsimp only [statesIntoPbSpec]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨rfl, rfl, hself_bnd, hself_al, hsret_bnd, hsret_al, hp_pb, hs_pb⟩
        Entails.rfl))))
    sep_cancel
  · intro _; dsimp only [statesIntoPbSpec]
    refine sepConj_mono_right _ (AtomSep.sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine AtomSep.sepExists_mono fun _ => AtomSep.sepExists_mono fun _ => ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hpa2, hsa2⟩ =>
      pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

theorem initInnerExtSound [SepPersistent ctx]
    (dqKey : Dfrac) (d : Direction) (authKey : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    Arm64ExtSound onExit ctx (initInnerExt F m deps dqKey d authKey physAvail slotsAvail)
      (initInnerStackOf deps.allocSN deps.authNewSN deps.intoPbSN) .sysv := by
  unfold initInnerExt
  refine arm64ExtSound_withCall ?_ (cc := aapcs64Sret 1) rfl rfl
    (intoPb_fnSpecAt F m deps d authKey physAvail slotsAvail)
  refine arm64ExtSound_withCall ?_ (cc := aapcs64CallConv 2 0 0 0 false) rfl rfl
    (authNew_fnSpecAt F m deps authKey (physAvail - optAllocPhysCost authKey.length)
      (slotsAvail - optAllocSlotsCost authKey.length))
  refine arm64ExtSound_withCall_abiCallOk_gpr ?_ rfl (Nat.le_refl _)
    (fun _ => by dsimp only [memcpyUninitSpec, aapcs64GprVals, List.getD]; exact Entails.rfl)
    (fun _ _ => by dsimp only [memcpyUninitSpec, aapcs64GprVals, List.getD]; exact Entails.rfl)
    (deps.memcpy_ok dqKey authKey)
  refine arm64ExtSound_withCall_abiCallOk_gpr ?_ rfl (Nat.le_refl _)
    (fun _ => by dsimp only [rdlAllocSpec, aapcs64GprVals, List.getD]; exact Entails.rfl)
    (fun _ _ => by dsimp only [rdlAllocSpec, aapcs64GprVals, List.getD]; exact Entails.rfl)
    (deps.alloc_ok physAvail slotsAvail)
  refine arm64ExtSound_withCall_abiCallOk_gpr ?_ rfl (Nat.le_refl _)
    (fun _ => by dsimp only [rustNoAllocShimSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [rustNoAllocShimSpec]; exact Entails.rfl)
    deps.shim_ok
  exact arm64ExtSound_empty _ _ _

theorem initInnerLinked [SepPersistent ctx]
    (dqKey : Dfrac) (d : Direction) (authKey : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : SpqrInitApiPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrInitInnerAtom pl) :
    Arm64ProgLinked onExit ctx
      (initInnerProg deps.allocSN deps.authNewSN deps.intoPbSN)
      (initInnerExt F m deps dqKey d authKey physAvail slotsAvail)
      (initInnerStackOf deps.allocSN deps.authNewSN deps.intoPbSN) .sysv := by
  refine arm64ProgLinked_add
    (arm64ProgLinked_empty (initInnerExtSound F m deps dqKey d authKey physAvail slotsAvail))
    (cc := spqrInitApiInner_cc) rfl ?_
  intro envCtx _ _ _ hCalls
  let maxCallee : Nat := max 16 (max deps.allocSN (max deps.authNewSN deps.intoPbSN))
  let cStack : Arm64AtomCalleeDesc → Nat := fun desc =>
    initInnerStackOf deps.allocSN deps.authNewSN deps.intoPbSN desc.sym
  have hMin := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_minSp_liveVeneers
    onExit spqrInitInnerAtom pl ctx spqrInitApiInner_ccTable spqrInitApiInner_cc
    spqrInitApiInner_hints spqrInitApiInner_l1 envCtx maxCallee cStack
    (by decide) (fun _ hl => hl) (by decide) hcode
    (Entails.trans (by sep_cancel) (initInner_liveVeneers pl hpl))
    spqrInitApiInner_atom_ok
    (fun desc hmem => by
      simp only [spqrInitApiInner_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
        simp only [cStack, initInnerStackOf, maxCallee] <;> omega)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      have hsig' : callConvToCallSig? calleeCc
          (initInnerStackOf deps.allocSN deps.authNewSN deps.intoPbSN desc.sym) .sysv = some sig := by
        simp only [spqrInitApiInner_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;> exact hsig
      have hfn := hCalls desc.sym desc.ccId calleeCc sig spec hcc hsig' hcall
      simp only [spqrInitApiInner_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
        · refine ⟨rfl, ?_⟩
          convert hfn using 2
          simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
            initInnerExt, initInnerSymAddr, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, authNewAtom,
            rustNoAllocShimSym, rustAllocSym, extMemcpySym, spqrStatesIntoPbSym]
          first | done | rfl)
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr spqrInitInnerAtom.id) ctx
      envCtx spqrInitApiInner_cc (initInnerStackNeed deps.allocSN deps.authNewSN deps.intoPbSN) .sysv
      (FrameChunksAbLayoutMin (initInnerStackNeed deps.allocSN deps.authNewSN deps.intoPbSN)
        spqrInitApiInner_hints.frameSize spqrInitApiInner_hints.chunks)
      spqrInitApiInner_l1 :=
    hMin.to_with (FrameChunksAbLayoutMin.nonempty _ _ _)
  exact hL1.of_refines
    (ProofLib.V4.L2.raiseFn_meta .erased spqrInitApiInner_l1 ProofLib.V4.L2.L2Hints.default).2.2
    (by sep_cancel)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased AtomSep.emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
      spqrInitApiInner_l1 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => nomatch h)
      (fun _ _ h => by simp [ProofLib.V4.L2.rawTableLookup, ProofLib.V4.L2.L2Hints.default] at h))

variable (K : MlKem) (x0 x3 : BitVec 64) (dqKey : Dfrac) (authKey : List (BitVec 8))
  (extraPre : SepProp) (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (fp : FrameProps ab)
include fp

/-- Shared B13 `States::into_pb` call + stack reclamation for both `.a2b` and `.b2a`. -/
theorem wp_b13_call (tag : BitVec 64) (d : Direction) (pa1 sa1 : Nat) (Scratch : SepProp)
    (hout_al : x0.toNat % 8 = 0) (hout_bnd : x0.toNat + 224 ≤ 2 ^ 64)
    (hphys : initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 d authKey ≤ physAvail)
    (hslots : initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 d authKey ≤ slotsAvail)
    (hpa1 : physAvail - (optAllocPhysCost authKey.length + deps.authNewPhys authKey) ≤ pa1)
    (hsa1 : slotsAvail - (optAllocSlotsCost authKey.length + deps.authNewSlots authKey) ≤ sa1)
    (hscr : Scratch ⊢ |==> (ptsToUninit (ab 0 + 0x3a8#64) 48 ∗ ptsToUninit (ab 0 + 0x3d8#64) 8)) :
    let prog := initInnerProg deps.allocSN deps.authNewSN deps.intoPbSN
    let ext := initInnerExt F m deps dqKey d authKey physAvail slotsAvail
    let retPost := initInnerRetPost F K m.Heap m.Block x0 x3 dqKey .v1 d authKey extraPre
      physAvail slotsAvail
      (initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 d authKey)
      (initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 d authKey) ab
    (StatesOwn m.Block (ab 0 + 8#64) .full (initInnerInitState F d authKey) ∗
      ptsToUninit (ab 0) 8 ∗ Scratch ∗ ptsToUninit x0 224 ∗
      ptsTo x3 dqKey authKey ∗ extraPre ∗ m.Heap pa1 sa1) ⊢
    wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext {} fun o _ => onExit o)
      .erased ext {} ab (fun o _ => onExit o) [ProofLib.V4.Op.call 4 5 [2, 0]]
      [Val.int .w64 x0, Val.int .w64 0#64, Val.int .w64 (ab 0 + 8#64),
       Val.int .w64 (ab 0 + 8#64), Val.int .w64 tag, Val.int .w64 x0]
      (fun env' =>
        wpTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext {} fun o _ => onExit o)
          .erased ext 13
          (wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext {} fun o _ => onExit o)
            .erased ext {} spqrInitApiInner_l2 ab retPost retPost fun o _ => onExit o)
          retPost retPost (ProofLib.V4.Term.ret []) env') := by
  intro prog ext retPost
  have hab0_bnd : (ab 0).toNat + 992 ≤ 2 ^ 64 := by have := fp.bnd410; omega
  dsimp only [initInnerPhysNeed, initInnerSlotsNeed] at hphys hslots
  refine wpProgOps_call_ext_sret_bupd (nArgs := 1) (sretPtr := x0) (xs := [ab 0 + 8#64])
    (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 0x3a8#64) 48 ∗
          ptsToUninit (ab 0 + 0x3d8#64) 8 ∗ ptsTo x3 dqKey authKey ∗ extraPre)
    rfl (ext_intoPb F m deps dqKey d authKey physAvail slotsAvail) rfl rfl ?_ ?_
  · dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
    refine Entails.trans (by sep_perm :
      _ ⊢ Scratch ∗ (StatesOwn m.Block (ab 0 + 8#64) .full (initInnerInitState F d authKey) ∗
        ptsToUninit x0 224 ∗ m.Heap pa1 sa1 ∗
        ptsToUninit (ab 0) 8 ∗ ptsTo x3 dqKey authKey ∗ extraPre)) ?_
    refine Entails.trans (sepConj_mono_left _ hscr) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa1))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa1))
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨fp.ab8_bnd3a0, fp.ab8_al, hout_bnd, hout_al,
        hpa1, hsa1, by omega, by omega⟩ Entails.rfl))
    sep_cancel
  · dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pa2 => ?_
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun sa2 => ?_
    refine Entails.trans (by sep_perm) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hpa2, hsa2⟩ => ?_
    prog_steps_block
    dsimp only [retPost, initInnerRetPost]
    prog_reclaim
    rw [initInnerPbVal_v1]
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList,
      OptPqRatchetInnerPBOwn, initInnerPhysNeed, initInnerSlotsNeed]
    refine Entails.trans ?_ (sepExists_intro _ pa2)
    refine Entails.trans ?_ (sepExists_intro _ sa2)
    refine pure_sepConj_intro_left ⟨hpa2, hsa2⟩ ?_
    sep_cancel

/-- Shared `Authenticator::new` call + relocation unpack for both B12 (`.a2b`) and B10 (`.b2a`). -/
theorem wp_auth_new_step (d : Direction) (hauth_lt62 : authKey.length < 2 ^ 62)
    (hphys : optAllocPhysCost authKey.length + deps.authNewPhys authKey ≤ physAvail)
    (hslots : optAllocSlotsCost authKey.length + deps.authNewSlots authKey ≤ slotsAvail)
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Frame : SepProp}
    (hargs : ProofLib.V4.envGetList env argVars =
      [Val.int .w64 (ab 0 + 0x3a8#64), Val.int .w64 (ab 0 + 8#64)] := by rfl)
    (hcont : ∀ (pa1 sa1 : Nat) (authBs : List (BitVec 8)) (Hauth : SepProp),
      physAvail - (optAllocPhysCost authKey.length + deps.authNewPhys authKey) ≤ pa1 →
      slotsAvail - (optAllocSlotsCost authKey.length + deps.authNewSlots authKey) ≤ sa1 →
      authBs.length = 48 →
      (∀ p', p'.toNat + 48 ≤ 2 ^ 64 →
        (ptsTo p' .full authBs ∗ Hauth) ⊢
          AuthenticatorOwn m.Block p' .full (Authenticator.new F authKey 1#64)) →
      (ptsTo (ab 0 + 0x3a8#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
        ptsTo (ab 0 + 0x3b8#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
        ptsTo (ab 0 + 0x3c8#64) .full (leBytes128 (word128OfBytesLE authBs 32)) ∗
        Hauth ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ m.Heap pa1 sa1 ∗ Frame) ⊢
      wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased
          (initInnerProg deps.allocSN deps.authNewSN deps.intoPbSN)
          (initInnerExt F m deps dqKey d authKey physAvail slotsAvail) {} fun o _ => onExit o)
        .erased (initInnerExt F m deps dqKey d authKey physAvail slotsAvail) {} ab
        (fun o _ => onExit o) rest env k) :
    (ptsToUninit (ab 0 + 0x3a8#64) 48 ∗ SpqrByteVecOwn m.Block (ab 0 + 8#64) .full authKey ∗
      m.Heap (physAvail - optAllocPhysCost authKey.length)
             (slotsAvail - optAllocSlotsCost authKey.length) ∗ Frame) ⊢
    wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased
        (initInnerProg deps.allocSN deps.authNewSN deps.intoPbSN)
        (initInnerExt F m deps dqKey d authKey physAvail slotsAvail) {} fun o _ => onExit o)
      .erased (initInnerExt F m deps dqKey d authKey physAvail slotsAvail) {} ab
      (fun o _ => onExit o) (ProofLib.V4.Op.call 3 4 argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr0 (nArgs := 2) (xs := [ab 0 + 0x3a8#64, ab 0 + 8#64]) (F := Frame)
    rfl (ext_authNew F m deps dqKey d authKey physAvail slotsAvail) hargs rfl ?_ ?_
  · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨fp.ab3a8_nz, fp.ab3a8_al, fp.ab3a8_bnd,
        fp.ab8_nz, fp.ab8_al, fp.ab8_bnd24, hauth_lt62, by omega, by omega⟩ Entails.rfl))
    sep_cancel
  · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pa1 => ?_
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun sa1 => ?_
    refine Entails.trans (by sep_perm) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hpa1, hsa1⟩ => ?_
    have hreloc := relocatable_authenticatorOwn m.Block (Authenticator.new F authKey 1#64)
      (ab 0 + 0x3a8#64) fp.ab3a8_bnd
    refine Entails.trans (sepConj_mono_left _ hreloc) ?_
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun authBs => ?_
    rw [sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun Hauth => ?_
    refine Entails.trans (by sep_perm) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hauth_len, hauth_rec⟩ => ?_
    rw [ptsTo_48_split_off (ab 0) 0x3a8#64 0x3b8#64 0x3c8#64 hauth_len]
    refine Entails.trans (by sep_perm)
      (hcont pa1 sa1 authBs Hauth (by omega) (by omega) hauth_len hauth_rec)

/-- Shared B12 (`a2b` `auth_new` + state construction -> B13) for empty and non-empty `authKey`. -/
theorem wp_b12 (hout_al : x0.toNat % 8 = 0) (hout_bnd : x0.toNat + 224 ≤ 2 ^ 64)
    (hauth_lt62 : authKey.length < 2 ^ 62)
    (hphys : initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 .a2b authKey ≤ physAvail)
    (hslots : initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 .a2b authKey ≤ slotsAvail) :
    let prog := initInnerProg deps.allocSN deps.authNewSN deps.intoPbSN
    let ext := initInnerExt F m deps dqKey .a2b authKey physAvail slotsAvail
    let retPost := initInnerRetPost F K m.Heap m.Block x0 x3 dqKey .v1 .a2b authKey extraPre
      physAvail slotsAvail
      (initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 .a2b authKey)
      (initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 .a2b authKey) ab
    (ptsToUninit (ab 0) 8 ∗ SpqrByteVecOwn m.Block (ab 0 + 8#64) .full authKey ∗
      ptsToUninit (ab 0 + 0x20#64) 904 ∗ ptsToUninit (ab 0 + 0x3a8#64) 48 ∗
      ptsToUninit (ab 0 + 0x3d8#64) 8 ∗ ptsToUninit x0 224 ∗
      ptsTo x3 dqKey authKey ∗ extraPre ∗
      m.Heap (physAvail - optAllocPhysCost authKey.length)
             (slotsAvail - optAllocSlotsCost authKey.length)) ⊢
    wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext {} fun o _ => onExit o)
      .erased ext {} spqrInitApiInner_l2 ab retPost retPost (fun o _ => onExit o)
      12 [Val.int .w64 x0, Val.int .w64 (ab 0 + 992#64)] := by
  intro prog ext retPost
  prog_enter; prog_steps_block
  rw [split_uninit_off (ab 0) 0x20#64 0x48#64 40 864 904]
  refine Entails.trans (by sep_perm)
    (wpOps_call_materialize (ab 0 + 0x48#64) 864 fun tail864 htail864 => ?_)
  dsimp only [initInnerPhysNeed, initInnerSlotsNeed] at hphys hslots
  refine Entails.trans (by sep_perm)
    (wp_auth_new_step F m deps dqKey authKey physAvail slotsAvail ab fp .a2b
      hauth_lt62 (by omega) (by omega) (Frame :=
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 0x20#64) 40 ∗
        ptsTo (ab 0 + 0x48#64) .full tail864 ∗ ptsToUninit (ab 0 + 0x3d8#64) 8 ∗
        ptsToUninit x0 224 ∗ ptsTo x3 dqKey authKey ∗ extraPre) rfl
      fun pa1 sa1 authBs Hauth hpa1 hsa1 hauth_len hauth_rec => ?_)
  rw [split_uninit_off (ab 0) 0x08#64 0x10#64 8 16 24,
      split_uninit_off (ab 0) 0x20#64 0x30#64 16 24 40,
      split_uninit_off (ab 0) 0x30#64 0x40#64 16 8 24]
  prog_steps_block; prog_enter; prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  have hab10_bnd : (ab 0 + 0x10#64).toNat + 48 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x10) (n2 := 48) (by have := fp.bnd410; omega)
  have hpack_st :
      (ptsToU64 (ab 0 + 8#64) .full 2#64 ∗ ptsTo (ab 0 + 0x10#64) .full authBs ∗ Hauth ∗
        ptsToU64 (ab 0 + 0x40#64) .full 1#64 ∗ ptsTo (ab 0 + 0x48#64) .full tail864) ⊢
      StatesOwn m.Block (ab 0 + 8#64) .full (initInnerInitState F .a2b authKey) := by
    dsimp only [initInnerInitState, StatesOwn, UnchunkedKeysUnsampledOwn]
    have huc_bnd : (ab 0 + 0x10#64).toNat + 0x38 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 0x10) (n2 := 0x38) (by have := fp.bnd410; omega)
    have ha10 : (ab 0 + 8#64) + 8#64 = ab 0 + 0x10#64 := by rw [BitVec.add_assoc]; rfl
    have ha40 : (ab 0 + 0x10#64) + 0x30#64 = ab 0 + 0x40#64 := by rw [BitVec.add_assoc]; rfl
    have ha48 : (ab 0 + 8#64) + 0x40#64 = ab 0 + 0x48#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha10, ha40, ha48]
    refine Entails.trans ?_ (sepExists_intro _ tail864)
    refine pure_sepConj_intro_left ⟨fp.ab8_bnd3a0, htail864⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_right _
      (sepConj_mono_left _ (pure_sepConj_intro_left huc_bnd Entails.rfl)))
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (ab 0 + 0x10#64) .full authBs ∗ Hauth) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (hauth_rec (ab 0 + 0x10#64) hab10_bnd)) ?_
    sep_cancel
  have hscr :
      (ptsTo (ab 0 + 0x3a8#64) .full authBs ∗ ptsToUninit (ab 0 + 0x3d8#64) 8) ⊢
      |==> (ptsToUninit (ab 0 + 0x3a8#64) 48 ∗ ptsToUninit (ab 0 + 0x3d8#64) 8) := by
    refine Entails.trans (sepConj_mono_left _
      (ProofLib.V4.Tactics.bupd_reclaim_ptsTo (L := AtomSep.IPM.instIpmLogicAtomSep) _ _)) ?_
    rw [hauth_len]; exact AtomSep.bupd_frame_r _ _
  refine Entails.trans ?_ (wp_b13_call F m deps K x0 x3 dqKey authKey extraPre
    physAvail slotsAvail ab fp 2#64 .a2b pa1 sa1 _ hout_al hout_bnd
    (by dsimp only [initInnerPhysNeed]; exact hphys)
    (by dsimp only [initInnerSlotsNeed]; exact hslots) hpa1 hsa1 hscr)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 0x10#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
         ptsTo (ab 0 + 0x20#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
         ptsTo (ab 0 + 0x30#64) .full (leBytes128 (word128OfBytesLE authBs 32))) ∗
        (ptsTo (ab 0 + 0x3a8#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
         ptsTo (ab 0 + 0x3b8#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
         ptsTo (ab 0 + 0x3c8#64) .full (leBytes128 (word128OfBytesLE authBs 32))) ∗ _) ?_
  rw [← ptsTo_48_split_off (ab 0) 0x10#64 0x20#64 0x30#64 hauth_len,
      ← ptsTo_48_split_off (ab 0) 0x3a8#64 0x3b8#64 0x3c8#64 hauth_len]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 8#64) .full 2#64 ∗ ptsTo (ab 0 + 0x10#64) .full authBs ∗ Hauth ∗
         ptsToU64 (ab 0 + 0x40#64) .full 1#64 ∗ ptsTo (ab 0 + 0x48#64) .full tail864) ∗ _) ?_
  exact Entails.trans (sepConj_mono_left _ hpack_st) (by sep_perm)

/-- Shared B10 (`b2a` `auth_new` + decoder initialization -> B13) for empty and non-empty `authKey`. -/
theorem wp_b10 (hout_al : x0.toNat % 8 = 0) (hout_bnd : x0.toNat + 224 ≤ 2 ^ 64)
    (hauth_lt62 : authKey.length < 2 ^ 62)
    (hphys : initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 .b2a authKey ≤ physAvail)
    (hslots : initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 .b2a authKey ≤ slotsAvail) :
    let prog := initInnerProg deps.allocSN deps.authNewSN deps.intoPbSN
    let ext := initInnerExt F m deps dqKey .b2a authKey physAvail slotsAvail
    let retPost := initInnerRetPost F K m.Heap m.Block x0 x3 dqKey .v1 .b2a authKey extraPre
      physAvail slotsAvail
      (initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 .b2a authKey)
      (initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 .b2a authKey) ab
    (ptsToUninit (ab 0) 8 ∗ SpqrByteVecOwn m.Block (ab 0 + 8#64) .full authKey ∗
      ptsToUninit (ab 0 + 0x20#64) 904 ∗ ptsToUninit (ab 0 + 0x3a8#64) 48 ∗
      ptsToUninit (ab 0 + 0x3d8#64) 8 ∗ ptsToUninit x0 224 ∗
      ptsTo x3 dqKey authKey ∗ extraPre ∗
      m.Heap (physAvail - optAllocPhysCost authKey.length)
             (slotsAvail - optAllocSlotsCost authKey.length)) ⊢
    wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext {} fun o _ => onExit o)
      .erased ext {} spqrInitApiInner_l2 ab retPost retPost (fun o _ => onExit o)
      10 [Val.int .w64 x0, Val.int .w64 (ab 0 + 992#64)] := by
  intro prog ext retPost
  prog_enter; prog_steps_block
  rw [split_uninit_off (ab 0) 0x20#64 0x1d1#64 433 471 904,
      split_uninit_off (ab 0) 0x1d1#64 0x1d8#64 7 464 471]
  refine Entails.trans (by sep_perm)
    (wpOps_call_materialize (ab 0 + 0x1d1#64) 7 fun decPad hdecPad => ?_)
  refine Entails.trans (by sep_perm)
    (wpOps_call_materialize (ab 0 + 0x1d8#64) 464 fun tail464 htail464 => ?_)
  dsimp only [initInnerPhysNeed, initInnerSlotsNeed] at hphys hslots
  refine Entails.trans (by sep_perm)
    (wp_auth_new_step F m deps dqKey authKey physAvail slotsAvail ab fp .b2a
      hauth_lt62 (by omega) (by omega) (Frame :=
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 0x20#64) 433 ∗
        ptsTo (ab 0 + 0x1d1#64) .full decPad ∗ ptsTo (ab 0 + 0x1d8#64) .full tail464 ∗
        ptsToUninit (ab 0 + 0x3d8#64) 8 ∗ ptsToUninit x0 224 ∗
        ptsTo x3 dqKey authKey ∗ extraPre) rfl
      fun pa1 sa1 authBs Hauth hpa1 hsa1 hauth_len hauth_rec => ?_)
  -- Abstract word128OfBytesLE and untouched frame atoms so prog_load/prog_steps stay O(1).
  generalize hw0 : word128OfBytesLE authBs 0 = w0
  generalize hw1 : word128OfBytesLE authBs 16 = w1
  generalize hw2 : word128OfBytesLE authBs 32 = w2
  let FbaseExpr : SepProp := Hauth ∗ m.Heap pa1 sa1 ∗ ptsToUninit (ab 0) 8 ∗
      ptsTo (ab 0 + 0x1d1#64) .full decPad ∗ ptsTo (ab 0 + 0x1d8#64) .full tail464 ∗
      ptsToUninit x0 224 ∗ ptsTo x3 dqKey authKey ∗ extraPre
  refine Entails.trans (by dsimp only [FbaseExpr]; sep_perm :
    _ ⊢ (ptsTo (ab 0 + 0x3a8#64) .full (leBytes128 w0) ∗
         ptsTo (ab 0 + 0x3b8#64) .full (leBytes128 w1) ∗
         ptsTo (ab 0 + 0x3c8#64) .full (leBytes128 w2) ∗
         ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 0x20#64) 433 ∗
         ptsToUninit (ab 0 + 0x3d8#64) 8) ∗ FbaseExpr) ?_
  generalize hFb : FbaseExpr = Fbase
  rw [split_uninit_off (ab 0) 0x08#64 0x10#64 8 16 24, split_uninit_off (ab 0) 0x20#64 0x30#64 16 417 433,
      split_uninit_off (ab 0) 0x30#64 0x40#64 16 401 417, split_uninit_off (ab 0) 0x40#64 0x1d0#64 400 1 401]
  prog_steps 8
  let Fmid : SepProp := ptsTo (ab 0 + 0x20#64) .full (ProofLib.V4.Val.encodeLE .w128 (.v128 w1)) ∗
      ptsTo (ab 0 + 0x10#64) .full (ProofLib.V4.Val.encodeLE .w128 (.v128 w0)) ∗
      ptsTo (ab 0 + 0x3d8#64) .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 1#64)) ∗
      ptsTo (ab 0 + 0x3a8#64) .full (leBytes128 w0) ∗ ptsTo (ab 0 + 0x3b8#64) .full (leBytes128 w1) ∗ Fbase
  refine Entails.trans (by dsimp only [Fmid]; sep_perm :
    _ ⊢ ptsTo (ab 0 + 0x3c8#64) .full (leBytes128 w2) ∗
        (ptsToUninit (ab 0 + 0x08#64) 8 ∗ ptsToUninit (ab 0 + 0x30#64) 16 ∗
         ptsToUninit (ab 0 + 0x40#64) 400 ∗ ptsToUninit (ab 0 + 0x1d0#64) 1) ∗ Fmid) ?_
  prog_load
  let FdecExpr : SepProp := ptsTo (ab 0 + 0x3c8#64) .full (leBytes128 w2) ∗ Fmid
  refine Entails.trans (by dsimp only [FdecExpr]; sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 0x08#64) 8 ∗ ptsToUninit (ab 0 + 0x30#64) 16 ∗
         ptsToUninit (ab 0 + 0x40#64) 400 ∗ ptsToUninit (ab 0 + 0x1d0#64) 1) ∗ FdecExpr) ?_
  generalize hFd : FdecExpr = Fdec
  rw [split_uninit_off (ab 0) 0x40#64 0x50#64 16 384 400, split_uninit_off (ab 0) 0x50#64 0x60#64 16 368 384,
      split_uninit_off (ab 0) 0x60#64 0x70#64 16 352 368, split_uninit_off (ab 0) 0x70#64 0x80#64 16 336 352,
      split_uninit_off (ab 0) 0x80#64 0x90#64 16 320 336, split_uninit_off (ab 0) 0x90#64 0xa0#64 16 304 320,
      split_uninit_off (ab 0) 0xa0#64 0xb0#64 16 288 304, split_uninit_off (ab 0) 0xb0#64 0xc0#64 16 272 288,
      split_uninit_off (ab 0) 0xc0#64 0xd0#64 16 256 272, split_uninit_off (ab 0) 0xd0#64 0xe0#64 16 240 256,
      split_uninit_off (ab 0) 0xe0#64 0xf0#64 16 224 240, split_uninit_off (ab 0) 0xf0#64 0x100#64 16 208 224,
      split_uninit_off (ab 0) 0x100#64 0x110#64 16 192 208, split_uninit_off (ab 0) 0x110#64 0x120#64 16 176 192,
      split_uninit_off (ab 0) 0x120#64 0x130#64 16 160 176, split_uninit_off (ab 0) 0x130#64 0x140#64 16 144 160,
      split_uninit_off (ab 0) 0x140#64 0x150#64 16 128 144, split_uninit_off (ab 0) 0x150#64 0x160#64 16 112 128,
      split_uninit_off (ab 0) 0x160#64 0x170#64 16 96 112, split_uninit_off (ab 0) 0x170#64 0x180#64 16 80 96,
      split_uninit_off (ab 0) 0x180#64 0x190#64 16 64 80, split_uninit_off (ab 0) 0x190#64 0x1a0#64 16 48 64,
      split_uninit_off (ab 0) 0x1a0#64 0x1b0#64 16 32 48, split_uninit_off (ab 0) 0x1b0#64 0x1c0#64 16 16 32]
  prog_steps_block; prog_enter; prog_steps_block
  subst Fdec Fbase w0 w1 w2
  dsimp only [FdecExpr, Fmid, FbaseExpr, ProofLib.V4.Val.encodeLE]
  simp only [leBytes128_0_0, leBytes128_1_0, leBytes128_2_0, leBytes128_0_2, leBytes128_0_48]
  have hab10_bnd : (ab 0 + 0x10#64).toNat + 48 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x10) (n2 := 48) (by have := fp.bnd410; omega)
  have hdec := pack_b2a_decoder m.Block (ab 0) decPad fp.bnd410 hdecPad
  have hpack_st :
      (ptsToU64 (ab 0 + 8#64) .full 7#64 ∗ ptsTo (ab 0 + 0x10#64) .full authBs ∗ Hauth ∗
        ptsToU64 (ab 0 + 0x40#64) .full 1#64 ∗
        PolyDecoderOwn m.Block (ab 0 + 0x48#64) .full
          { ptsNeeded := 48, pts := List.replicate 16 SortedSetPt.new, isComplete := false } ∗
        ptsTo (ab 0 + 0x1d8#64) .full tail464) ⊢
      StatesOwn m.Block (ab 0 + 8#64) .full (initInnerInitState F .b2a authKey) := by
    dsimp only [initInnerInitState, StatesOwn, UnchunkedNoHeaderReceivedOwn]
    have huc_bnd : (ab 0 + 0x10#64).toNat + 0x38 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 0x10) (n2 := 0x38) (by have := fp.bnd410; omega)
    have ha10 : (ab 0 + 8#64) + 8#64 = ab 0 + 0x10#64 := by rw [BitVec.add_assoc]; rfl
    have ha40 : (ab 0 + 0x10#64) + 0x30#64 = ab 0 + 0x40#64 := by rw [BitVec.add_assoc]; rfl
    have ha48 : (ab 0 + 8#64) + 0x40#64 = ab 0 + 0x48#64 := by rw [BitVec.add_assoc]; rfl
    have ha1d8 : (ab 0 + 8#64) + 0x1d0#64 = ab 0 + 0x1d8#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha10, ha40, ha48, ha1d8]
    refine Entails.trans ?_ (sepExists_intro _ tail464)
    refine pure_sepConj_intro_left ⟨fp.ab8_bnd3a0, htail464⟩ ?_
    refine Entails.trans ?_ (sepConj_mono_right _
      (sepConj_mono_left _ (pure_sepConj_intro_left huc_bnd Entails.rfl)))
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (ab 0 + 0x10#64) .full authBs ∗ Hauth) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (hauth_rec (ab 0 + 0x10#64) hab10_bnd)) ?_
    sep_cancel
  have hscr :
      (ptsTo (ab 0 + 0x3a8#64) .full authBs ∗ ptsToU64 (ab 0 + 0x3d8#64) .full 1#64) ⊢
      |==> (ptsToUninit (ab 0 + 0x3a8#64) 48 ∗ ptsToUninit (ab 0 + 0x3d8#64) 8) :=
    ProofLib.Core.V5.bupd_sep_pair
      (by rw [← hauth_len]; exact ProofLib.V4.Tactics.bupd_reclaim_ptsTo (L := AtomSep.IPM.instIpmLogicAtomSep) _ _)
      (ProofLib.Core.V5.ptsToU64_to_uninit (ab 0 + 0x3d8#64) 1#64)
  refine Entails.trans ?_ (wp_b13_call F m deps K x0 x3 dqKey authKey extraPre
    physAvail slotsAvail ab fp 7#64 .b2a pa1 sa1 _ hout_al hout_bnd
    (by dsimp only [initInnerPhysNeed]; exact hphys)
    (by dsimp only [initInnerSlotsNeed]; exact hslots) hpa1 hsa1 hscr)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 0x10#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
         ptsTo (ab 0 + 0x20#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
         ptsTo (ab 0 + 0x30#64) .full (leBytes128 (word128OfBytesLE authBs 32))) ∗
        (ptsTo (ab 0 + 0x3a8#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
         ptsTo (ab 0 + 0x3b8#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
         ptsTo (ab 0 + 0x3c8#64) .full (leBytes128 (word128OfBytesLE authBs 32))) ∗
        (ptsTo (ab 0 + 0x40#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
         ptsTo (ab 0 + 0x50#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗ ptsTo (ab 0 + 0x60#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
         ptsTo (ab 0 + 0x70#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ ptsTo (ab 0 + 0x80#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
         ptsTo (ab 0 + 0x90#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗ ptsTo (ab 0 + 0xa0#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
         ptsTo (ab 0 + 0xb0#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗ ptsTo (ab 0 + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
         ptsTo (ab 0 + 0xd0#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ ptsTo (ab 0 + 0xe0#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
         ptsTo (ab 0 + 0xf0#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗ ptsTo (ab 0 + 0x100#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
         ptsTo (ab 0 + 0x110#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗ ptsTo (ab 0 + 0x120#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
         ptsTo (ab 0 + 0x130#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ ptsTo (ab 0 + 0x140#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
         ptsTo (ab 0 + 0x150#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗ ptsTo (ab 0 + 0x160#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
         ptsTo (ab 0 + 0x170#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗ ptsTo (ab 0 + 0x180#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
         ptsTo (ab 0 + 0x190#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ ptsTo (ab 0 + 0x1a0#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
         ptsTo (ab 0 + 0x1b0#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗ ptsTo (ab 0 + 0x1c0#64) .full (leBytes64 0#64 ++ leBytes64 48#64) ∗
         ptsTo (ab 0 + 0x1d0#64) .full [0#8] ∗ ptsTo (ab 0 + 0x1d1#64) .full decPad) ∗ _) ?_
  rw [← ptsTo_48_split_off (ab 0) 0x10#64 0x20#64 0x30#64 hauth_len,
      ← ptsTo_48_split_off (ab 0) 0x3a8#64 0x3b8#64 0x3c8#64 hauth_len]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hdec))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 8#64) .full 7#64 ∗ ptsTo (ab 0 + 0x10#64) .full authBs ∗ Hauth ∗
         ptsToU64 (ab 0 + 0x40#64) .full 1#64 ∗
         PolyDecoderOwn m.Block (ab 0 + 0x48#64) .full
           { ptsNeeded := 48, pts := List.replicate 16 SortedSetPt.new, isComplete := false } ∗
         ptsTo (ab 0 + 0x1d8#64) .full tail464) ∗ _) ?_
  exact Entails.trans (sepConj_mono_left _ hpack_st) (by sep_perm)

/-- Dispatches post-clone continuation to B12 (`.a2b`) or B10 (`.b2a`). -/
theorem wp_post_clone (d : Direction) (hout_al : x0.toNat % 8 = 0)
    (hout_bnd : x0.toNat + 224 ≤ 2 ^ 64) (hauth_lt62 : authKey.length < 2 ^ 62)
    (hphys : initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 d authKey ≤ physAvail)
    (hslots : initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 d authKey ≤ slotsAvail) :
    let prog := initInnerProg deps.allocSN deps.authNewSN deps.intoPbSN
    let ext := initInnerExt F m deps dqKey d authKey physAvail slotsAvail
    let retPost := initInnerRetPost F K m.Heap m.Block x0 x3 dqKey .v1 d authKey extraPre
      physAvail slotsAvail
      (initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 d authKey)
      (initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 d authKey) ab
    (ptsToUninit (ab 0) 8 ∗ SpqrByteVecOwn m.Block (ab 0 + 8#64) .full authKey ∗
      ptsToUninit (ab 0 + 0x20#64) 904 ∗ ptsToUninit (ab 0 + 0x3a8#64) 48 ∗
      ptsToUninit (ab 0 + 0x3d8#64) 8 ∗ ptsToUninit x0 224 ∗
      ptsTo x3 dqKey authKey ∗ extraPre ∗
      m.Heap (physAvail - optAllocPhysCost authKey.length)
             (slotsAvail - optAllocSlotsCost authKey.length)) ⊢
    wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext {} fun o _ => onExit o)
      .erased ext {} spqrInitApiInner_l2 ab retPost retPost (fun o _ => onExit o)
      (match d with | .a2b => 12 | .b2a => 10)
      [Val.int .w64 x0, Val.int .w64 (ab 0 + 992#64)] := by
  cases d
  · exact wp_b12 F m deps K x0 x3 dqKey authKey extraPre physAvail slotsAvail ab fp
      hout_al hout_bnd hauth_lt62 hphys hslots
  · exact wp_b10 F m deps K x0 x3 dqKey authKey extraPre physAvail slotsAvail ab fp
      hout_al hout_bnd hauth_lt62 hphys hslots

end InitInnerProof

/-- Verifies `spqrInitInnerAtom` (`spqr::init_inner`) against `spqrInitInnerSpec`. -/
public theorem spqr_init_inner_atom_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrInitApiDeps F onExit pl ctx m)
    (outPtr authPtr : BitVec 64) (dqKey : Dfrac)
    (v : Version) (d : Direction) (authKey : List (BitVec 8))
    (extraPre : SepProp) (physAvail slotsAvail : Nat)
    (hpl : SpqrInitApiPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded spqrInitInnerAtom pl)
    (hmax : authKey.length ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.atomAddr spqrInitInnerAtom.id) ctx
      (spqrInitInnerSpec F K m.Heap m.Block outPtr authPtr dqKey v d authKey
        extraPre extraPre physAvail slotsAvail
        (initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys v d authKey)
        (initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots v d authKey)
        (initInnerStackNeed deps.allocSN deps.authNewSN deps.intoPbSN)) := by
  by_cases hsn : initInnerStackNeed deps.allocSN deps.authNewSN deps.intoPbSN ≤ 18446744073709551600
  · let ext := initInnerExt F m deps dqKey d authKey physAvail slotsAvail
    let prog := initInnerProg deps.allocSN deps.authNewSN deps.intoPbSN
    let stOf := initInnerStackOf deps.allocSN deps.authNewSN deps.intoPbSN
    let physNeed := initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys v d authKey
    let slotsNeed := initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots v d authKey
    let stackNeed := initInnerStackNeed deps.allocSN deps.authNewSN deps.intoPbSN
    refine abiCallOk_of_wpProgCall_gpr (P := prog) (ext := ext) (tp := 0#64)
      (stackOf := stOf) (flavor := .sysv) (sym := 5) (ccId := 0) (nArgs := 5) (nRets := 0)
      (initInnerLinked F m deps dqKey d authKey physAvail slotsAvail hpl hcode)
      rfl (Nat.le_refl _)
      (fun xs =>
        ⌜xs.getD 0 0#64 = outPtr ∧ BitVec.truncate 32 (xs.getD 1 0#64) = v.toI32 ∧
          BitVec.truncate 32 (xs.getD 2 0#64) = d.toI32 ∧ xs.getD 3 0#64 = authPtr ∧
          xs.getD 4 0#64 = BitVec.ofNat 64 authKey.length ∧
          outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 224 ≤ 2 ^ 64 ∧
          authPtr ≠ 0#64 ∧ authKey.length < 2 ^ 62 ∧ authPtr.toNat + authKey.length ≤ 2 ^ 64 ∧
          physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit outPtr 224 ∗ ptsTo authPtr dqKey authKey ∗
        m.Heap physAvail slotsAvail ∗ extraPre)
      (fun _ _ =>
        ∃ₛ physAfter slotsAfter : Nat,
          ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
          OptPqRatchetInnerPBOwn m.Block outPtr .full (initInnerPbVal F K v d authKey) ∗
          ptsTo authPtr dqKey authKey ∗ m.Heap physAfter slotsAfter ∗ extraPre)
      (fun _ => by dsimp only [spqrInitInnerSpec, aapcs64GprVals, List.getD]; exact Entails.rfl)
      (fun _ _ => by dsimp only [spqrInitInnerSpec, aapcs64GprVals, List.getD]; exact Entails.rfl)
      ?_
    intro xs hxs
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons] at hxs <;> try omega
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine Entails.trans (Entails.trans (sepConj_mono_left _ (by sep_cancel : ctx ⊢ AtomSep.emp))
      (Entails.of_eq (emp_sepConj _))) ?_
    refine AtomSep.pure_sepConj_elim_left fun
      ⟨hx0, hx1, hx2, hx3, hx4, _, hout_al, hout_bnd, _, hauth_lt62, hauth_bnd,
        hphys, hslots⟩ => ?_
    subst hx0 hx3 hx4
    cases v with
    | v0 =>
      rw [ptsToUninit_split2 x0 8 216 (by decide)]
      prog_materialize (x0 + 8#64); intro outTail houtTail
      prog_inline; intro ab _; dsimp only [List.map]
      prog_enter; prog_steps_block
      prog_branch_true by simp [Version.toI32] at hx1; simp [hx1]
      prog_steps_block; prog_reclaim
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, physNeed, slotsNeed,
        initInnerPhysNeed, initInnerSlotsNeed, initInnerPbVal, OptPqRatchetInnerPBOwn]
      refine Entails.trans ?_ (sepExists_intro _ physAvail)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ outTail))
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨hout_bnd, houtTail⟩ Entails.rfl))
      unfold nicheMinus3Word ptsToU64; sep_cancel
    | v1 =>
      prog_inline; intro ab hab; dsimp only [List.map]
      obtain ⟨sp0, hsp0_al, hsp0_min, hab_eq⟩ := hab
      have hsp0_ge : stackNeed ≤ sp0.toNat := hsp0_min hsn
      have hsp0_1040 : 1040 ≤ sp0.toNat := by dsimp only [stackNeed, initInnerStackNeed] at hsp0_ge; omega
      have hab0 : ab 0 = sp0 - 1040#64 := by
        rw [hab_eq]; change sp0 + (-1040#64) = sp0 - 1040#64; rw [BitVec.sub_eq_add_neg]
      have hab0_bnd410 : (ab 0).toNat + 0x410 ≤ 2 ^ 64 := by
        rw [hab0]
        have hf : (1040#64 : BitVec 64).toNat = 1040 := rfl
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hf]; omega)]
        have := sp0.isLt; omega
      obtain ⟨hab8_nz, hab8_al, hab8_bnd24⟩ := sp_off_props sp0 0x410 0x08 24 hsp0_al hsp0_1040
        (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨_, _, hab8_bnd3a0⟩ := sp_off_props sp0 0x410 0x08 0x3a0 hsp0_al hsp0_1040
        (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hab3a8_nz, hab3a8_al, hab3a8_bnd⟩ := sp_off_props sp0 0x410 0x3a8 48 hsp0_al hsp0_1040
        (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [← hab0] at hab8_nz hab8_al hab8_bnd24 hab8_bnd3a0 hab3a8_nz hab3a8_al hab3a8_bnd
      let fp : FrameProps ab :=
        ⟨hab0_bnd410, hab8_nz, hab8_al, hab8_bnd24, hab8_bnd3a0, hab3a8_nz, hab3a8_al, hab3a8_bnd⟩
      have hlt63 : authKey.length < 2 ^ 63 := by omega
      have hlt64 : authKey.length < 2 ^ 64 := by omega
      have htoNat : (BitVec.ofNat 64 authKey.length).toNat = authKey.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
      prog_enter; prog_steps_block
      prog_branch_false by simp [Version.toI32] at hx1; simp [hx1]
      prog_steps_block
      have hd : (x2 &&& 1#64 == 0#64) =
          (match (generalizing := false) d with | .a2b => true | .b2a => false) := by
        rw [bv64_and_one_eq_zero_iff, hx2]; cases d <;> decide
      rw [hd]
      cases d <;> (
        dsimp only
        simp only [↓reduceIte, Bool.false_eq_true]
        by_cases hkz : authKey.length = 0
        · prog_alloca_split (ab 0) into [8, 16, 8, 904, 48, 8]
          prog_steps_block
          prog_branch_true by simp [hkz]
          prog_steps_block
          dsimp only [ProofLib.V4.Val.encodeLE]
          rw [ptsToU64_of_leBytes128_01 (ab 0 + 8#64)]
          have hpack_v := pack_cloned_byteVec m.Block (ab 0 + 8#64) 1#64 authKey
            fp.ab8_bnd24 hlt63 (by decide) (by rw [hkz]; decide)
          simp only [hkz, ↓reduceIte, BitVec.add_assoc] at hpack_v
          have hheap_eq : m.Heap physAvail slotsAvail =
              m.Heap (physAvail - optAllocPhysCost authKey.length)
                     (slotsAvail - optAllocSlotsCost authKey.length) := by
            simp [optAllocPhysCost, optAllocSlotsCost, hkz]
          refine Entails.trans ?_ (wp_post_clone F m deps K x0 x3 dqKey authKey extraPre
            physAvail slotsAvail ab fp _ hout_al hout_bnd hauth_lt62 hphys hslots)
          rw [hheap_eq]; simp only [BitVec.add_assoc]
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU64 (ab 0 + 8#64) .full 0#64 ∗ ptsToU64 (ab 0 + 16#64) .full 1#64 ∗
                 ptsToU64 (ab 0 + 24#64) .full 0#64 ∗ AtomSep.emp) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hpack_v) ?_
          sep_cancel
        · prog_alloca_split (ab 0) into [8, 8, 8, 8, 904, 48, 8]
          prog_steps_block
          prog_branch_false by have hne := ofNat64_ne_zero_of_pos hkz hlt64; simp [hne]
          dsimp only [physNeed, slotsNeed, initInnerPhysNeed, initInnerSlotsNeed,
            optAllocPhysCost, optAllocSlotsCost] at hphys hslots
          simp only [hkz, ↓reduceIte] at hphys hslots
          have hreq_max := req_le_max_of_phys_avail (req := authKey.length) (by omega) hmax
          prog_steps_block
          refine wpProgOps_call_ext_gpr0 (nArgs := 0) (xs := []) (F := _)
            rfl (ext_shim F m deps dqKey _ authKey physAvail slotsAvail) rfl rfl
            (by rw [emp_sepConj]; exact Entails.rfl) ?_
          rw [emp_sepConj]; prog_steps_block
          refine wpProgOps_call_ext_gpr1 (nArgs := 2) (xs := [BitVec.ofNat 64 authKey.length, 1#64])
            (F := ptsToUninit x0 224 ∗ ptsTo x3 dqKey authKey ∗ extraPre ∗
                  ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
                  ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                  ptsToUninit (ab 0 + 32#64) 904 ∗ ptsToUninit (ab 0 + 936#64) 48 ∗
                  ptsToUninit (ab 0 + 984#64) 8)
            rfl (ext_alloc F m deps dqKey _ authKey physAvail slotsAvail) rfl rfl ?_ ?_
          · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            change (_ ∗ ⌜_⌝ ∗ (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
              ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
              ptsToUninit (ab 0 + 32#64) 904 ∗ ptsToUninit (ab 0 + 936#64) 48 ∗
              ptsToUninit (ab 0 + 984#64) 8) ∗ AtomSep.emp) ⊢ _
            rw [htoNat]
            refine Entails.trans ?_ (sepConj_mono_left _
              (pure_sepConj_intro_left ⟨by omega, hreq_max, by decide, by change 1 ≤ _; omega, by omega, by omega⟩ Entails.rfl))
            sep_cancel
          · intro bufPtr
            dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            rw [htoNat, sepConj_assoc]
            refine AtomSep.pure_sepConj_elim_left fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
            prog_steps_block
            prog_branch_false by simp [hbuf_nz]
            prog_steps_block
            dsimp only [ProofLib.V4.Val.encodeLE]
            refine wpProgOps_call_ext_gpr1 (nArgs := 3)
              (xs := [bufPtr, x3, BitVec.ofNat 64 authKey.length])
              (F := m.Block bufPtr authKey.length ∗
                    m.Heap (physAvail - mallocPhysCost authKey.length)
                           (slotsAvail - mallocSlotsCost authKey.length) ∗
                    ptsToUninit x0 224 ∗ extraPre ∗ ptsToUninit (ab 0) 8 ∗
                    ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 authKey.length) ∗
                    ptsToU64 (ab 0 + 16#64) .full bufPtr ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
                    ptsToUninit (ab 0 + 32#64) 904 ∗ ptsToUninit (ab 0 + 936#64) 48 ∗
                    ptsToUninit (ab 0 + 984#64) 8)
              rfl (ext_memcpy F m deps dqKey _ authKey physAvail slotsAvail) rfl rfl ?_ ?_
            · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              rw [htoNat]
              refine Entails.trans ?_ (sepConj_mono_left _
                (pure_sepConj_intro_left ⟨rfl, hbuf_bnd, hauth_bnd⟩ Entails.rfl))
              sep_cancel
            · intro rMc
              dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              prog_steps 3
              dsimp only [ProofLib.V4.Val.encodeLE]
              have hpack_v := pack_cloned_byteVec m.Block (ab 0 + 8#64) bufPtr authKey
                fp.ab8_bnd24 hlt63 hbuf_nz hbuf_bnd
              simp only [hkz, ↓reduceIte, BitVec.add_assoc] at hpack_v
              have hheap_eq :
                  m.Heap (physAvail - mallocPhysCost authKey.length)
                         (slotsAvail - mallocSlotsCost authKey.length) =
                  m.Heap (physAvail - optAllocPhysCost authKey.length)
                         (slotsAvail - optAllocSlotsCost authKey.length) := by
                simp [optAllocPhysCost, optAllocSlotsCost, hkz]
              refine Entails.trans ?_ (wp_post_clone F m deps K x0 x3 dqKey authKey extraPre
                physAvail slotsAvail ab fp _ hout_al hout_bnd hauth_lt62
                (by dsimp only [initInnerPhysNeed, optAllocPhysCost]; simp only [hkz, ↓reduceIte]; exact hphys)
                (by dsimp only [initInnerSlotsNeed, optAllocSlotsCost]; simp only [hkz, ↓reduceIte]; exact hslots))
              rw [hheap_eq]
              refine Entails.trans (by sep_perm :
                _ ⊢ (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 authKey.length) ∗
                     ptsToU64 (ab 0 + 16#64) .full bufPtr ∗
                     ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 authKey.length) ∗
                     (ptsTo bufPtr .full authKey ∗ m.Block bufPtr authKey.length)) ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ hpack_v) ?_
              sep_cancel)
  · apply AbiCallOk.of_exact_stack; intro rb hsp
    have hgt : 18446744073709551600 < initInnerStackNeed deps.allocSN deps.authNewSN deps.intoPbSN := by omega
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (stackBelow_false_of_gt hsp hgt)))) ?_
    refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜False⌝ ∗ (ctx ∗ regsOwn rb ∗ _)) ?_
    exact Reaches.pure_left False.elim

end LibsignalBinary.Proofs.Spqr.InitApiInner
