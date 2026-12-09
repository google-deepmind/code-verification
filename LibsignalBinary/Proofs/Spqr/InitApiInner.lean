/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.InitApiDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn

/-!
# SPQR v1.6.0 Machine-Code Proof of `spqr::init_inner` (`InitApiInner`)

Verifies `spqrInitInnerAtom` (`spqr::init_inner`) against `spqrInitInnerSpec` across `.v0` and
`.v1` (`Direction.a2b` and `Direction.b2a`, empty and non-empty `authKey`) in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.InitApiInner

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsToUninit_add sepConj_assoc
  sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Version Direction Authenticator SortedSetPt
)
open LibsignalBinary.Proofs.Spqr.Defs (
  AuthenticatorOwn PolyDecoderOwn
  reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus3Word OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_authenticatorOwn
  ptsToUninit_split2 reaches_reloc_4th
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedKeysUnsampledOwn UnchunkedNoHeaderReceivedOwn StatesOwn
  statesIntoPbSpec_frameX16 statesIntoPbSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrInitInnerAtom initInnerPbVal spqrInitInnerSpec
  reaches_materialize_4th reaches_materialize_5th
)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  SimdD8To15Eq SpqrInitApiPlacement SpqrInitApiDeps
  authNewSpec_frameX16 authNewSpec_frameX30
  optAllocPhysCost optAllocSlotsCost initInnerInitState
  initInnerPhysNeed initInnerSlotsNeed initInnerStackNeed
  initInnerPbVal_v1 req_le_max_of_phys_avail
  ptsToU64_pair_eq pack_cloned_byteVec sp_off_props ofNat64_ne_zero_of_pos
  ptsTo_48_split_add pack_b2a_decoder
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  authNewSpec_frameX16 authNewSpec_frameX30
  statesIntoPbSpec_frameX16 statesIntoPbSpec_frameX30

private theorem zext_trunc32_1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
private theorem zext_trunc32_2 : BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 := rfl
private theorem zext_trunc32_7 : BitVec.zeroExtend 64 (BitVec.truncate 32 7#64) = 7#64 := rfl
private theorem zext_trunc32_48 : BitVec.zeroExtend 64 (BitVec.truncate 32 48#64) = 48#64 := rfl

theorem split_uninit_zero (b o2 : BitVec 64) (n1 n2 m : Nat)
    (hn : n1 + n2 = m := by rfl)
    (ho : BitVec.ofNat 64 n1 = o2 := by rfl)
    (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    ptsToUninit b m = (ptsToUninit b n1 ∗ ptsToUninit (b + o2) n2) := by
  subst hn ho
  exact ptsToUninit_add h64

theorem split_uninit_off (b o o2 : BitVec 64) (n1 n2 m : Nat)
    (hn : n1 + n2 = m := by rfl)
    (ho : o + BitVec.ofNat 64 n1 = o2 := by decide)
    (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    ptsToUninit (b + o) m =
      (ptsToUninit (b + o) n1 ∗ ptsToUninit (b + o2) n2) := by
  subst hn ho
  rw [ptsToUninit_add h64, BitVec.add_assoc]

private theorem ptsTo_48_split_off (b o o16 o32 : BitVec 64) {bs : List (BitVec 8)}
    (h : bs.length = 48)
    (h16 : o + 16#64 = o16 := by decide)
    (h32 : o + 32#64 = o32 := by decide) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (b + o16) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (b + o32) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  subst h16 h32
  exact ptsTo_48_split_add b o h

private theorem ptsTo_48_from_32_16 (b o o32 : BitVec 64) {bs : List (BitVec 8)}
    (h : bs.length = 48) (h32 : o + 32#64 = o32 := by decide) :
    (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE bs 0) ++
        leBytes128 (word128OfBytesLE bs 16)) ∗
     ptsTo (b + o32) .full (leBytes128 (word128OfBytesLE bs 32))) =
    ptsTo (b + o) .full bs := by
  subst h32
  have h1 : (leBytes128 (word128OfBytesLE bs 0)).length = 16 := rfl
  have h2 : (leBytes128 (word128OfBytesLE bs 16)).length = 16 := rfl
  rw [ptsTo_append (addr := b + o) (by rw [h1, h2]; decide), h1,
      BitVec.add_assoc, sepConj_assoc, ← ptsTo_48_split_add b o h]

theorem simd_step1 (rb : MachineRegs) {a b : MachineRegs}
    (hcs : CalleeSavedPreserved a b)
    (h8 : a.simd.v8 = rb.simd.v8 := by rfl) (h9 : a.simd.v9 = rb.simd.v9 := by rfl)
    (h10 : a.simd.v10 = rb.simd.v10 := by rfl) (h11 : a.simd.v11 = rb.simd.v11 := by rfl)
    (h12 : a.simd.v12 = rb.simd.v12 := by rfl) (h13 : a.simd.v13 = rb.simd.v13 := by rfl)
    (h14 : a.simd.v14 = rb.simd.v14 := by rfl) (h15 : a.simd.v15 = rb.simd.v15 := by rfl) :
    SimdD8To15Eq rb b :=
  { d8_eq := by rw [hcs.d8_eq, h8]
    d9_eq := by rw [hcs.d9_eq, h9]
    d10_eq := by rw [hcs.d10_eq, h10]
    d11_eq := by rw [hcs.d11_eq, h11]
    d12_eq := by rw [hcs.d12_eq, h12]
    d13_eq := by rw [hcs.d13_eq, h13]
    d14_eq := by rw [hcs.d14_eq, h14]
    d15_eq := by rw [hcs.d15_eq, h15] }

theorem simd_stepN {rb prev a b : MachineRegs}
    (hcs : CalleeSavedPreserved a b) (hp : SimdD8To15Eq rb prev)
    (h8 : a.simd.v8 = prev.simd.v8 := by rfl) (h9 : a.simd.v9 = prev.simd.v9 := by rfl)
    (h10 : a.simd.v10 = prev.simd.v10 := by rfl) (h11 : a.simd.v11 = prev.simd.v11 := by rfl)
    (h12 : a.simd.v12 = prev.simd.v12 := by rfl) (h13 : a.simd.v13 = prev.simd.v13 := by rfl)
    (h14 : a.simd.v14 = prev.simd.v14 := by rfl) (h15 : a.simd.v15 = prev.simd.v15 := by rfl) :
    SimdD8To15Eq rb b :=
  { d8_eq := by rw [hcs.d8_eq, h8, hp.d8_eq]
    d9_eq := by rw [hcs.d9_eq, h9, hp.d9_eq]
    d10_eq := by rw [hcs.d10_eq, h10, hp.d10_eq]
    d11_eq := by rw [hcs.d11_eq, h11, hp.d11_eq]
    d12_eq := by rw [hcs.d12_eq, h12, hp.d12_eq]
    d13_eq := by rw [hcs.d13_eq, h13, hp.d13_eq]
    d14_eq := by rw [hcs.d14_eq, h14, hp.d14_eq]
    d15_eq := by rw [hcs.d15_eq, h15, hp.d15_eq] }

private theorem cs_for_after_auth {rb b cur : MachineRegs}
    (hs : SimdD8To15Eq rb b)
    (hsp : cur.sp = rb.sp - 1040#64 := by rfl) (hx29 : cur.x29 = rb.sp - 48#64 := by rfl)
    (hx19 : cur.x19 = rb.x0 := by rfl)
    (hx22 : cur.x22 = rb.x22 := by rfl) (hx23 : cur.x23 = rb.x23 := by rfl)
    (hx24 : cur.x24 = rb.x24 := by rfl) (hx25 : cur.x25 = rb.x25 := by rfl)
    (hx26 : cur.x26 = rb.x26 := by rfl) (hx27 : cur.x27 = rb.x27 := by rfl)
    (hx28 : cur.x28 = rb.x28 := by rfl)
    (h8 : cur.simd.v8 = b.simd.v8 := by rfl) (h9 : cur.simd.v9 = b.simd.v9 := by rfl)
    (h10 : cur.simd.v10 = b.simd.v10 := by rfl) (h11 : cur.simd.v11 = b.simd.v11 := by rfl)
    (h12 : cur.simd.v12 = b.simd.v12 := by rfl) (h13 : cur.simd.v13 = b.simd.v13 := by rfl)
    (h14 : cur.simd.v14 = b.simd.v14 := by rfl) (h15 : cur.simd.v15 = b.simd.v15 := by rfl) :
    CalleeSavedPreserved
      { rb with sp := rb.sp - 1040#64, x29 := rb.sp - 48#64, x19 := rb.x0,
                x20 := cur.x20, x21 := cur.x21 } cur :=
  { x19_eq := hx19, x20_eq := rfl, x21_eq := rfl, x22_eq := hx22, x23_eq := hx23,
    x24_eq := hx24, x25_eq := hx25, x26_eq := hx26, x27_eq := hx27, x28_eq := hx28,
    x29_eq := hx29, sp_eq := hsp,
    d8_eq := by rw [h8, hs.d8_eq], d9_eq := by rw [h9, hs.d9_eq],
    d10_eq := by rw [h10, hs.d10_eq], d11_eq := by rw [h11, hs.d11_eq],
    d12_eq := by rw [h12, hs.d12_eq], d13_eq := by rw [h13, hs.d13_eq],
    d14_eq := by rw [h14, hs.d14_eq], d15_eq := by rw [h15, hs.d15_eq] }

theorem reaches_unpack_budget_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Nat → Nat → Prop} {Body : Nat → Nat → SepProp}
    {post : BitVec 64 → SepProp}
    (hk : ∀ pa sa : Nat, P pa sa →
      Reaches onExit pc (A ∗ B ∗ C ∗ Body pa sa ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ pa sa : Nat, ⌜P pa sa⌝ ∗ Body pa sa) ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm :
    (A ∗ B ∗ C ∗ (∃ₛ pa sa : Nat, ⌜P pa sa⌝ ∗ Body pa sa) ∗ rest) ⊢
    (∃ₛ pa : Nat, (∃ₛ sa : Nat, ⌜P pa sa⌝ ∗ Body pa sa)) ∗ (A ∗ B ∗ C ∗ rest)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro pa
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa
  refine Reaches.mono_pre (by sep_perm :
    (⌜P pa sa⌝ ∗ Body pa sa) ∗ (A ∗ B ∗ C ∗ rest) ⊢
    ⌜P pa sa⌝ ∗ (A ∗ B ∗ C ∗ Body pa sa ∗ rest)) ?_
  exact Reaches.pure_left (hk pa sa)

theorem reaches_unpack_drop_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Nat → Prop} {Body : Nat → SepProp}
    {post : BitVec 64 → SepProp}
    (hk : ∀ pa : Nat, P pa →
      Reaches onExit pc (A ∗ B ∗ C ∗ Body pa ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ pa : Nat, ⌜P pa⌝ ∗ Body pa) ∗ rest) post := by
  refine Reaches.mono_pre (by sep_perm :
    (A ∗ B ∗ C ∗ (∃ₛ pa : Nat, ⌜P pa⌝ ∗ Body pa) ∗ rest) ⊢
    (∃ₛ pa : Nat, ⌜P pa⌝ ∗ Body pa) ∗ (A ∗ B ∗ C ∗ rest)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro pa
  refine Reaches.mono_pre (by sep_perm :
    (⌜P pa⌝ ∗ Body pa) ∗ (A ∗ B ∗ C ∗ rest) ⊢
    ⌜P pa⌝ ∗ (A ∗ B ∗ C ∗ Body pa ∗ rest)) ?_
  exact Reaches.pure_left (hk pa)

theorem reaches_drop_pure_6 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜P⌝ ∗ rest) post := by
  refine Reaches.mono_pre ?_ hk
  sep_cancel

private def InitInnerFrameSavedOwn (rb : MachineRegs) (stackNeed : Nat) : SepProp :=
  ptsTo (rb.sp - 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
  StackBelow (rb.sp - 1040#64) (stackNeed - 1040)

set_option maxHeartbeats 400000 in
private theorem init_inner_after_auth (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrInitApiDeps F onExit pl ctx m)
    (rb rbA : MachineRegs) (dqKey : Dfrac)
    (d : Direction) (authKey : List (BitVec 8))
    (extraPre : SepProp) (physAvail slotsAvail pa1 sa1 : Nat)
    (hpl : SpqrInitApiPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded spqrInitInnerAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 1040 ≤ rb.sp.toNat)
    (hout_al : rb.x0.toNat % 8 = 0)
    (hout_bnd : rb.x0.toNat + 0xe0 ≤ 2 ^ 64)
    (hpa1 : physAvail - (optAllocPhysCost authKey.length + deps.authNewPhys authKey) ≤ pa1)
    (hsa1 : slotsAvail - (optAllocSlotsCost authKey.length + deps.authNewSlots authKey) ≤ sa1)
    (hphys_pb : deps.intoPbPhys (initInnerInitState F d authKey) ≤ pa1)
    (hslots_pb : deps.intoPbSlots (initInnerInitState F d authKey) ≤ sa1)
    (hcsA : CalleeSavedPreserved
      { rb with sp := rb.sp - 1040#64, x29 := rb.sp - 48#64, x19 := rb.x0,
                x20 := rbA.x20, x21 := rbA.x21 } rbA) :
    let spF := rb.sp - 1040#64
    let pcAfter : BitVec 64 := match d with
      | .a2b => pl.atomAddr spqrInitInnerAtom.id + 0x170#64
      | .b2a => pl.atomAddr spqrInitInnerAtom.id + 0xc4#64
    Reaches onExit pcAfter
      (ctx ∗
        regsOwn rbA ∗
        ptsToUninit spF 8 ∗
        AuthenticatorOwn m.Block (spF + 0x3a8#64) .full (Authenticator.new F authKey 1#64) ∗
        ptsToUninit (spF + 8#64) 24 ∗
        ptsToUninit (spF + 0x20#64) 904 ∗
        ptsToUninit (spF + 0x3d8#64) 8 ∗
        InitInnerFrameSavedOwn rb
          (initInnerStackNeed deps.allocSN deps.authNewSN deps.intoPbSN) ∗
        ptsToUninit rb.x0 0xe0 ∗
        ptsTo rb.x3 dqKey authKey ∗
        m.Heap pa1 sa1 ∗
        extraPre)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp (initInnerStackNeed deps.allocSN deps.authNewSN deps.intoPbSN) ∗
          (∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 d authKey ≤ physAfter ∧
              slotsAvail - initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 d authKey ≤ slotsAfter⌝ ∗
            OptPqRatchetInnerPBOwn m.Block rb.x0 .full (initInnerPbVal F K .v1 d authKey) ∗
            ptsTo rb.x3 dqKey authKey ∗
            m.Heap physAfter slotsAfter ∗
            extraPre)) := by
  intro spF pcAfter
  have hven_pb := hpl.ven_ii_into_pb
  unfold InitInnerFrameSavedOwn
  dsimp only [initInnerStackNeed, spF] at *
  have hrbA : rbA = { rbA with sp := rb.sp - 1040#64, x29 := rb.sp - 48#64, x19 := rb.x0 } := by
    have hspA := hcsA.sp_eq; have hx29A := hcsA.x29_eq; have hx19A := hcsA.x19_eq
    cases rbA; simp_all
  conv in regsOwn _ => rw [hrbA]
  have hspF_bnd : (rb.sp - 1040#64).toNat + 0x410 ≤ 2 ^ 64 := by
    have hf : (1040#64 : BitVec 64).toNat = 1040 := rfl
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hf]; omega)]
    have := rb.sp.isLt; omega
  obtain ⟨_, hsp8_al, hsp8_bnd3a0⟩ :=
    sp_off_props rb.sp 0x410 0x08 0x3a0 hsp hsp_bound (by decide) (by decide)
      (by decide) (by decide) (by decide)
  obtain ⟨_, _, hsp3a8_bnd⟩ :=
    sp_off_props rb.sp 0x410 0x3a8 48 hsp hsp_bound (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hsp10_bnd : ((rb.sp - 1040#64) + 0x10#64).toNat + 48 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x10) (n2 := 48) (by omega)
  refine reaches_reloc_4th
    (relocatable_authenticatorOwn m.Block (Authenticator.new F authKey 1#64))
    hsp3a8_bnd fun authBs Hauth hauth_len hauth_rec => ?_
  rw [ptsTo_48_split_off (rb.sp - 1040#64) 0x3a8#64 0x3b8#64 0x3c8#64 hauth_len]
  have hmerge928 :
      (ptsToUninit ((rb.sp - 1040#64) + 8#64) 24 ∗
        ptsToUninit ((rb.sp - 1040#64) + 0x20#64) 904) =
      ptsToUninit ((rb.sp - 1040#64) + 8#64) 928 :=
    (split_uninit_off (rb.sp - 1040#64) 8#64 0x20#64 24 904 928).symm
  sep_rw [Entails.of_eq hmerge928]
  cases d with
  | a2b =>
    dsimp only [pcAfter]
    rw [split_uninit_off (rb.sp - 1040#64) 0x08#64 0x10#64 8 920 928,
        split_uninit_off (rb.sp - 1040#64) 0x10#64 0x30#64 32 888 920,
        split_uninit_off (rb.sp - 1040#64) 0x30#64 0x40#64 16 872 888,
        split_uninit_off (rb.sp - 1040#64) 0x40#64 0x48#64 8 864 872]
    simp only [sepConj_assoc]
    refine reaches_materialize_5th ((rb.sp - 1040#64) + 0x48#64) 864 fun tail864 htail864 => ?_
    sym_steps
    simp only [zext_trunc32_1, zext_trunc32_2]
    sep_rw [Entails.of_eq (ptsTo_48_from_32_16 (rb.sp - 1040#64) 0x10#64 0x30#64 hauth_len)]
    sep_rw [hauth_rec ((rb.sp - 1040#64) + 0x10#64) hsp10_bnd]
    have hpack_st :
        (ptsToU64 ((rb.sp - 1040#64) + 8#64) .full 2#64 ∗
          AuthenticatorOwn m.Block ((rb.sp - 1040#64) + 0x10#64) .full
            (Authenticator.new F authKey 1#64) ∗
          ptsToU64 ((rb.sp - 1040#64) + 0x40#64) .full 1#64 ∗
          ptsTo ((rb.sp - 1040#64) + 0x48#64) .full tail864) ⊢
        StatesOwn m.Block ((rb.sp - 1040#64) + 8#64) .full
          (initInnerInitState F .a2b authKey) := by
      dsimp only [initInnerInitState, StatesOwn, UnchunkedKeysUnsampledOwn]
      have huc_bnd : ((rb.sp - 1040#64) + 0x10#64).toNat + 0x38 ≤ 2 ^ 64 :=
        add_ofNat_bound (n1 := 0x10) (n2 := 0x38) (by omega)
      have ha10 : ((rb.sp - 1040#64) + 8#64) + 8#64 = (rb.sp - 1040#64) + 0x10#64 := by
        rw [BitVec.add_assoc]; rfl
      have ha40 : ((rb.sp - 1040#64) + 0x10#64) + 0x30#64 = (rb.sp - 1040#64) + 0x40#64 := by
        rw [BitVec.add_assoc]; rfl
      have ha48 : ((rb.sp - 1040#64) + 8#64) + 0x40#64 = (rb.sp - 1040#64) + 0x48#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha10, ha40, ha48]
      refine Entails.trans ?_ (sepExists_intro _ tail864)
      refine pure_sepConj_intro_left ⟨hsp8_bnd3a0, htail864⟩ ?_
      refine Entails.trans ?_ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_sepConj_intro_left huc_bnd Entails.rfl)))
      sep_cancel
    sep_rw [hpack_st]
    have hpb_call := deps.states_into_pb_ok ((rb.sp - 1040#64) + 8#64) rb.x0
      (initInnerInitState F .a2b authKey) pa1 sa1
      hsp8_bnd3a0 hsp8_al hout_bnd hout_al
    sym_call hpb_call
    refine reaches_unpack_budget_4th fun pa2 sa2 ⟨hpa2, hsa2⟩ => ?_
    simp only [sepConj_assoc]
    sym_steps
    sym_stack_free
    sym_ret
    rw [initInnerPbVal_v1]
    dsimp only [OptPqRatchetInnerPBOwn, initInnerPhysNeed, initInnerSlotsNeed]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pa2)
    refine Entails.trans ?_ (sepExists_intro _ sa2)
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    sep_cancel
  | b2a =>
    dsimp only [pcAfter]
    rw [split_uninit_off (rb.sp - 1040#64) 0x08#64 0x10#64 8 920 928,
        split_uninit_off (rb.sp - 1040#64) 0x10#64 0x40#64 48 872 920,
        split_uninit_off (rb.sp - 1040#64) 0x40#64 0x1d1#64 401 471 872,
        split_uninit_off (rb.sp - 1040#64) 0x1d1#64 0x1d8#64 7 464 471]
    simp only [sepConj_assoc]
    refine reaches_materialize_4th ((rb.sp - 1040#64) + 0x1d1#64) 7 fun decPad hdecPad => ?_
    refine reaches_materialize_5th ((rb.sp - 1040#64) + 0x1d8#64) 464 fun tail464 htail464 => ?_
    rw [split_uninit_off (rb.sp - 1040#64) 0x10#64 0x30#64 32 16 48,
        split_uninit_off (rb.sp - 1040#64) 0x40#64 0x1d0#64 400 1 401,
        split_uninit_off (rb.sp - 1040#64) 0x40#64 0x50#64 16 384 400,
        split_uninit_off (rb.sp - 1040#64) 0x50#64 0x60#64 16 368 384,
        split_uninit_off (rb.sp - 1040#64) 0x60#64 0x70#64 16 352 368,
        split_uninit_off (rb.sp - 1040#64) 0x70#64 0x80#64 16 336 352,
        split_uninit_off (rb.sp - 1040#64) 0x80#64 0x90#64 16 320 336,
        split_uninit_off (rb.sp - 1040#64) 0x90#64 0xa0#64 16 304 320,
        split_uninit_off (rb.sp - 1040#64) 0xa0#64 0xb0#64 16 288 304,
        split_uninit_off (rb.sp - 1040#64) 0xb0#64 0xc0#64 16 272 288,
        split_uninit_off (rb.sp - 1040#64) 0xc0#64 0xd0#64 16 256 272,
        split_uninit_off (rb.sp - 1040#64) 0xd0#64 0xe0#64 16 240 256,
        split_uninit_off (rb.sp - 1040#64) 0xe0#64 0xf0#64 16 224 240,
        split_uninit_off (rb.sp - 1040#64) 0xf0#64 0x100#64 16 208 224,
        split_uninit_off (rb.sp - 1040#64) 0x100#64 0x110#64 16 192 208,
        split_uninit_off (rb.sp - 1040#64) 0x110#64 0x120#64 16 176 192,
        split_uninit_off (rb.sp - 1040#64) 0x120#64 0x130#64 16 160 176,
        split_uninit_off (rb.sp - 1040#64) 0x130#64 0x140#64 16 144 160,
        split_uninit_off (rb.sp - 1040#64) 0x140#64 0x150#64 16 128 144,
        split_uninit_off (rb.sp - 1040#64) 0x150#64 0x160#64 16 112 128,
        split_uninit_off (rb.sp - 1040#64) 0x160#64 0x170#64 16 96 112,
        split_uninit_off (rb.sp - 1040#64) 0x170#64 0x180#64 16 80 96,
        split_uninit_off (rb.sp - 1040#64) 0x180#64 0x190#64 16 64 80,
        split_uninit_off (rb.sp - 1040#64) 0x190#64 0x1a0#64 16 48 64,
        split_uninit_off (rb.sp - 1040#64) 0x1a0#64 0x1b0#64 16 32 48,
        split_uninit_off (rb.sp - 1040#64) 0x1b0#64 0x1c0#64 16 16 32]
    sym_steps
    simp only [zext_trunc32_1, zext_trunc32_2, zext_trunc32_7, zext_trunc32_48]
    sep_rw [Entails.of_eq (ptsTo_48_from_32_16 (rb.sp - 1040#64) 0x10#64 0x30#64 hauth_len)]
    sep_rw [hauth_rec ((rb.sp - 1040#64) + 0x10#64) hsp10_bnd]
    have hdec := pack_b2a_decoder m.Block (rb.sp - 1040#64) decPad hspF_bnd hdecPad
    sep_rw [hdec]
    have hpack_st :
        (ptsToU64 ((rb.sp - 1040#64) + 8#64) .full 7#64 ∗
          AuthenticatorOwn m.Block ((rb.sp - 1040#64) + 0x10#64) .full
            (Authenticator.new F authKey 1#64) ∗
          ptsToU64 ((rb.sp - 1040#64) + 0x40#64) .full 1#64 ∗
          PolyDecoderOwn m.Block ((rb.sp - 1040#64) + 0x48#64) .full
            { ptsNeeded := 48, pts := List.replicate 16 SortedSetPt.new, isComplete := false } ∗
          ptsTo ((rb.sp - 1040#64) + 0x1d8#64) .full tail464) ⊢
        StatesOwn m.Block ((rb.sp - 1040#64) + 8#64) .full
          (initInnerInitState F .b2a authKey) := by
      dsimp only [initInnerInitState, StatesOwn, UnchunkedNoHeaderReceivedOwn]
      have huc_bnd : ((rb.sp - 1040#64) + 0x10#64).toNat + 0x38 ≤ 2 ^ 64 :=
        add_ofNat_bound (n1 := 0x10) (n2 := 0x38) (by omega)
      have ha10 : ((rb.sp - 1040#64) + 8#64) + 8#64 = (rb.sp - 1040#64) + 0x10#64 := by
        rw [BitVec.add_assoc]; rfl
      have ha40 : ((rb.sp - 1040#64) + 0x10#64) + 0x30#64 = (rb.sp - 1040#64) + 0x40#64 := by
        rw [BitVec.add_assoc]; rfl
      have ha48 : ((rb.sp - 1040#64) + 8#64) + 0x40#64 = (rb.sp - 1040#64) + 0x48#64 := by
        rw [BitVec.add_assoc]; rfl
      have ha1d8 : ((rb.sp - 1040#64) + 8#64) + 0x1d0#64 = (rb.sp - 1040#64) + 0x1d8#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha10, ha40, ha48, ha1d8]
      refine Entails.trans ?_ (sepExists_intro _ tail464)
      refine pure_sepConj_intro_left ⟨hsp8_bnd3a0, htail464⟩ ?_
      refine Entails.trans ?_ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_sepConj_intro_left huc_bnd Entails.rfl)))
      sep_cancel
    sep_rw [hpack_st]
    have hpb_call := deps.states_into_pb_ok ((rb.sp - 1040#64) + 8#64) rb.x0
      (initInnerInitState F .b2a authKey) pa1 sa1
      hsp8_bnd3a0 hsp8_al hout_bnd hout_al
    sym_call hpb_call
    refine reaches_unpack_budget_4th fun pa2 sa2 ⟨hpa2, hsa2⟩ => ?_
    simp only [sepConj_assoc]
    sym_steps
    sym_stack_free
    sym_ret
    rw [initInnerPbVal_v1]
    dsimp only [OptPqRatchetInnerPBOwn, initInnerPhysNeed, initInnerSlotsNeed]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ pa2)
    refine Entails.trans ?_ (sepExists_intro _ sa2)
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    sep_cancel

set_option maxHeartbeats 400000 in
/-- Verifies `spqrInitInnerAtom` (`spqr::init_inner`) against `spqrInitInnerSpec`. -/
theorem spqr_init_inner_atom_ok (F : ShaCompress) (K : MlKem)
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
  have hven_s1 := hpl.ven_ii_shim1; have hven_a1 := hpl.ven_ii_alloc1
  have hven_m1 := hpl.ven_ii_memcpy1; have hven_s2 := hpl.ven_ii_shim2
  have hven_a2 := hpl.ven_ii_alloc2; have hven_m2 := hpl.ven_ii_memcpy2
  have hven_au1 := hpl.ven_ii_auth1; have hven_au2 := hpl.ven_ii_auth2
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [spqrInitInnerSpec]
  refine reaches_pull_pure_4 fun
    ⟨hx0, hx1, hx2, hx3, hx4, _, hout_al, hout_bnd, _, hauth_lt62, hauth_bnd,
      hphys, hslots⟩ => ?_
  subst hx0 hx3
  cases v with
  | v0 =>
    dsimp only [initInnerStackNeed]
    rw [ptsToUninit_split2 rb.x0 8 216 (by decide), sepConj_assoc]
    refine reaches_materialize_5th (rb.x0 + 8#64) 216 fun outTail houtTail => ?_
    sym_stack_alloc 0x410
    sym_steps
    sym_branch hbr_v
    · sym_steps
      sym_stack_free
      sym_ret
      dsimp only [initInnerPhysNeed, initInnerSlotsNeed, initInnerPbVal, OptPqRatchetInnerPBOwn] at *
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ physAvail)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ outTail))
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨hout_bnd, houtTail⟩ Entails.rfl))
      unfold nicheMinus3Word ptsToU64
      sep_cancel
    · exfalso
      dsimp only [Version.toI32] at hx1
      rw [hx1] at hbr_v
      simp at hbr_v
  | v1 =>
    have hlt63 : authKey.length < 2 ^ 63 := by omega
    have hlt64 : authKey.length < 2 ^ 64 := by omega
    have htoNat : (BitVec.ofNat 64 authKey.length).toNat = authKey.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    dsimp only [initInnerStackNeed]
    sym_stack_alloc 0x410
    sym_steps
    have hspF_norm : rb.sp - 48#64 - 992#64 = rb.sp - 1040#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have hsub3a8 : rb.sp - 48#64 - 0x38#64 = (rb.sp - 1040#64) + 0x3a8#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have hsp1008 : (rb.sp - 1040#64) + 1008#64 = rb.sp - 32#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have hsp_saved32' : (rb.sp - 32#64) + 16#64 = rb.sp - 16#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    simp only [hx4, hspF_norm, hsp1008, hsp_saved32']
    obtain ⟨hsp8_nz, hsp8_al, hsp8_bnd24⟩ :=
      sp_off_props rb.sp 0x410 0x08 24 hsp hsp_bound (by decide) (by decide)
        (by decide) (by decide) (by decide)
    obtain ⟨hsp3a8_nz, hsp3a8_al, hsp3a8_bnd⟩ :=
      sp_off_props rb.sp 0x410 0x3a8 48 hsp hsp_bound (by decide) (by decide)
        (by decide) (by decide) (by decide)
    rw [split_uninit_zero (rb.sp - 1040#64) 8#64 8 984 992,
        split_uninit_off (rb.sp - 1040#64) 0x08#64 0x20#64 24 960 984,
        split_uninit_off (rb.sp - 1040#64) 0x20#64 0x3a8#64 904 56 960,
        split_uninit_off (rb.sp - 1040#64) 0x3a8#64 0x3d8#64 48 8 56]
    sym_branch hbr_v
    · exfalso
      dsimp only [Version.toI32] at hx1
      rw [hx1] at hbr_v
      simp at hbr_v
    · sym_steps
      cases d with
      | a2b =>
        sym_branch hbr_d
        · dsimp only [initInnerPhysNeed, initInnerSlotsNeed] at hphys hslots
          by_cases hkz : authKey.length = 0
          · have hbv0 : BitVec.ofNat 64 authKey.length = 0#64 := by rw [hkz]
            rw [hbv0]
            sym_steps
            simp only [zext_trunc32_1, hsub3a8]
            rw [← ptsToU64_pair_eq ((rb.sp - 1040#64) + 8#64) 0#64 1#64]
            have ha10 : ((rb.sp - 1040#64) + 8#64) + 8#64 = (rb.sp - 1040#64) + 0x10#64 := by
              rw [BitVec.add_assoc]; rfl
            have ha18 : (rb.sp - 1040#64) + 0x18#64 = ((rb.sp - 1040#64) + 8#64) + 16#64 := by
              rw [BitVec.add_assoc]; rfl
            rw [ha18]
            have hpack_v := pack_cloned_byteVec m.Block ((rb.sp - 1040#64) + 8#64) 1#64 authKey
              hsp8_bnd24 hlt63 (by decide) (by rw [hkz]; decide)
            simp only [hkz, ↓reduceIte] at hpack_v
            sep_rw [hpack_v]
            dsimp only [optAllocPhysCost, optAllocSlotsCost] at hphys hslots
            simp only [hkz, ↓reduceIte, Nat.zero_add] at hphys hslots
            have hauth_call := deps.auth_new_ok ((rb.sp - 1040#64) + 0x3a8#64)
              ((rb.sp - 1040#64) + 8#64) authKey physAvail slotsAvail
              hsp3a8_nz hsp3a8_al hsp3a8_bnd hsp8_nz hsp8_al hsp8_bnd24
            sym_call hauth_call
            have hs1 := simd_step1 rb (by assumption)
            refine reaches_unpack_budget_4th fun pa1 sa1 ⟨hpa1, hsa1⟩ => ?_
            simp only [sepConj_assoc]
            sym_bind_regs rbCur
            refine Reaches.mono_pre (by unfold InitInnerFrameSavedOwn; sep_perm)
              (init_inner_after_auth F K m deps rb rbCur dqKey .a2b authKey extraPre
                physAvail slotsAvail pa1 sa1 hpl hcode hsp hsp_bound hout_al hout_bnd
                (by dsimp only [optAllocPhysCost]; simp only [hkz, ↓reduceIte, Nat.zero_add]; omega)
                (by dsimp only [optAllocSlotsCost]; simp only [hkz, ↓reduceIte, Nat.zero_add]; omega)
                (by omega) (by omega) (cs_for_after_auth (cur := rbCur) hs1))
          · dsimp only [optAllocPhysCost, optAllocSlotsCost] at hphys hslots
            simp only [hkz, ↓reduceIte] at hphys hslots
            have hreq_max := req_le_max_of_phys_avail (req := authKey.length) (by omega) hmax
            sym_branch hcbz
            · exfalso
              exact ofNat64_ne_zero_of_pos hkz hlt64 (beq_iff_eq.mp hcbz)
            · sym_steps
              sym_call deps.shim_ok
              have hs1 := simd_step1 rb (by assumption)
              sym_steps
              simp only [zext_trunc32_1]
              have hreq1 : 1 ≤ (BitVec.ofNat 64 authKey.length).toNat := by rw [htoNat]; omega
              have hreqM : (BitVec.ofNat 64 authKey.length).toNat ≤ MAX_MALLOC_REQ := by
                rw [htoNat]; exact hreq_max
              have hreqP : mallocPhysCost (BitVec.ofNat 64 authKey.length).toNat ≤ physAvail := by
                rw [htoNat]; omega
              have hreqS : mallocSlotsCost (BitVec.ofNat 64 authKey.length).toNat ≤ slotsAvail := by
                rw [htoNat]; omega
              have halloc := deps.alloc_ok physAvail slotsAvail
              sym_call halloc
              have hs2 := simd_stepN (by assumption) hs1
              refine reaches_pull_pure_4 fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
              sym_branch hcbz_oom
              · exfalso
                exact hbuf_nz (beq_iff_eq.mp hcbz_oom)
              · sym_steps
                simp only [htoNat]
                have hsrc_mc : rb.x3.toNat + (BitVec.ofNat 64 authKey.length).toNat ≤ 2 ^ 64 := by
                  rw [htoNat]; exact hauth_bnd
                have hlen_mc : authKey.length = (BitVec.ofNat 64 authKey.length).toNat := htoNat.symm
                have hmc := deps.memcpy_ok dqKey authKey
                sym_call hmc
                have hs3 := simd_stepN (by assumption) hs2
                refine reaches_drop_pure_6 ?_
                sym_steps
                simp only [hsub3a8]
                rw [← ptsToU64_pair_eq ((rb.sp - 1040#64) + 8#64)
                  (BitVec.ofNat 64 authKey.length) _]
                have hpack_v := pack_cloned_byteVec m.Block ((rb.sp - 1040#64) + 8#64) _ authKey
                  hsp8_bnd24 hlt63 hbuf_nz (by omega)
                simp only [hkz, ↓reduceIte] at hpack_v ⊢
                sep_rw [hpack_v]
                have hauth_call := deps.auth_new_ok ((rb.sp - 1040#64) + 0x3a8#64)
                  ((rb.sp - 1040#64) + 8#64) authKey
                  (physAvail - mallocPhysCost authKey.length)
                  (slotsAvail - mallocSlotsCost authKey.length)
                  hsp3a8_nz hsp3a8_al hsp3a8_bnd hsp8_nz hsp8_al hsp8_bnd24
                sym_call hauth_call
                have hs4 := simd_stepN (by assumption) hs3
                refine reaches_unpack_budget_4th fun pa1 sa1 ⟨hpa1, hsa1⟩ => ?_
                simp only [sepConj_assoc]
                sym_bind_regs rbCur
                refine Reaches.mono_pre (by unfold InitInnerFrameSavedOwn; sep_perm)
                  (init_inner_after_auth F K m deps rb rbCur dqKey .a2b authKey extraPre
                    physAvail slotsAvail pa1 sa1 hpl hcode hsp hsp_bound hout_al hout_bnd
                    (by dsimp only [optAllocPhysCost]; simp only [hkz, ↓reduceIte]; omega)
                    (by dsimp only [optAllocSlotsCost]; simp only [hkz, ↓reduceIte]; omega)
                    (by omega) (by omega) (cs_for_after_auth (cur := rbCur) hs4))
        · exfalso
          have hbit0 : rb.x2.getLsbD 0 = (BitVec.truncate 32 rb.x2).getLsbD 0 := by
            rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]; simp
          dsimp only [Direction.toI32] at hx2
          rw [hbit0, hx2] at hbr_d
          simp at hbr_d
      | b2a =>
        sym_branch hbr_d
        · exfalso
          have hbit0 : rb.x2.getLsbD 0 = (BitVec.truncate 32 rb.x2).getLsbD 0 := by
            rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]; simp
          dsimp only [Direction.toI32] at hx2
          rw [hbit0, hx2] at hbr_d
          simp at hbr_d
        · dsimp only [initInnerPhysNeed, initInnerSlotsNeed] at hphys hslots
          by_cases hkz : authKey.length = 0
          · have hbv0 : BitVec.ofNat 64 authKey.length = 0#64 := by rw [hkz]
            rw [hbv0]
            sym_steps
            simp only [zext_trunc32_1, hsub3a8]
            rw [← ptsToU64_pair_eq ((rb.sp - 1040#64) + 8#64) 0#64 1#64]
            have ha18 : (rb.sp - 1040#64) + 0x18#64 = ((rb.sp - 1040#64) + 8#64) + 16#64 := by
              rw [BitVec.add_assoc]; rfl
            rw [ha18]
            have hpack_v := pack_cloned_byteVec m.Block ((rb.sp - 1040#64) + 8#64) 1#64 authKey
              hsp8_bnd24 hlt63 (by decide) (by rw [hkz]; decide)
            simp only [hkz, ↓reduceIte] at hpack_v
            sep_rw [hpack_v]
            dsimp only [optAllocPhysCost, optAllocSlotsCost] at hphys hslots
            simp only [hkz, ↓reduceIte, Nat.zero_add] at hphys hslots
            have hauth_call := deps.auth_new_ok ((rb.sp - 1040#64) + 0x3a8#64)
              ((rb.sp - 1040#64) + 8#64) authKey physAvail slotsAvail
              hsp3a8_nz hsp3a8_al hsp3a8_bnd hsp8_nz hsp8_al hsp8_bnd24
            sym_call hauth_call
            have hs1 := simd_step1 rb (by assumption)
            refine reaches_unpack_budget_4th fun pa1 sa1 ⟨hpa1, hsa1⟩ => ?_
            simp only [sepConj_assoc]
            sym_bind_regs rbCur
            refine Reaches.mono_pre (by unfold InitInnerFrameSavedOwn; sep_perm)
              (init_inner_after_auth F K m deps rb rbCur dqKey .b2a authKey extraPre
                physAvail slotsAvail pa1 sa1 hpl hcode hsp hsp_bound hout_al hout_bnd
                (by dsimp only [optAllocPhysCost]; simp only [hkz, ↓reduceIte, Nat.zero_add]; omega)
                (by dsimp only [optAllocSlotsCost]; simp only [hkz, ↓reduceIte, Nat.zero_add]; omega)
                (by omega) (by omega) (cs_for_after_auth (cur := rbCur) hs1))
          · dsimp only [optAllocPhysCost, optAllocSlotsCost] at hphys hslots
            simp only [hkz, ↓reduceIte] at hphys hslots
            have hreq_max := req_le_max_of_phys_avail (req := authKey.length) (by omega) hmax
            sym_branch hcbz
            · exfalso
              exact ofNat64_ne_zero_of_pos hkz hlt64 (beq_iff_eq.mp hcbz)
            · sym_steps
              sym_call deps.shim_ok
              have hs1 := simd_step1 rb (by assumption)
              sym_steps
              simp only [zext_trunc32_1]
              have hreq1 : 1 ≤ (BitVec.ofNat 64 authKey.length).toNat := by rw [htoNat]; omega
              have hreqM : (BitVec.ofNat 64 authKey.length).toNat ≤ MAX_MALLOC_REQ := by
                rw [htoNat]; exact hreq_max
              have hreqP : mallocPhysCost (BitVec.ofNat 64 authKey.length).toNat ≤ physAvail := by
                rw [htoNat]; omega
              have hreqS : mallocSlotsCost (BitVec.ofNat 64 authKey.length).toNat ≤ slotsAvail := by
                rw [htoNat]; omega
              have halloc := deps.alloc_ok physAvail slotsAvail
              sym_call halloc
              have hs2 := simd_stepN (by assumption) hs1
              refine reaches_pull_pure_4 fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
              sym_branch hcbz_oom
              · exfalso
                exact hbuf_nz (beq_iff_eq.mp hcbz_oom)
              · sym_steps
                simp only [htoNat]
                have hsrc_mc : rb.x3.toNat + (BitVec.ofNat 64 authKey.length).toNat ≤ 2 ^ 64 := by
                  rw [htoNat]; exact hauth_bnd
                have hlen_mc : authKey.length = (BitVec.ofNat 64 authKey.length).toNat := htoNat.symm
                have hmc := deps.memcpy_ok dqKey authKey
                sym_call hmc
                have hs3 := simd_stepN (by assumption) hs2
                refine reaches_drop_pure_6 ?_
                sym_steps
                simp only [hsub3a8]
                rw [← ptsToU64_pair_eq ((rb.sp - 1040#64) + 8#64)
                  (BitVec.ofNat 64 authKey.length) _]
                have hpack_v := pack_cloned_byteVec m.Block ((rb.sp - 1040#64) + 8#64) _ authKey
                  hsp8_bnd24 hlt63 hbuf_nz (by omega)
                simp only [hkz, ↓reduceIte] at hpack_v ⊢
                sep_rw [hpack_v]
                have hauth_call := deps.auth_new_ok ((rb.sp - 1040#64) + 0x3a8#64)
                  ((rb.sp - 1040#64) + 8#64) authKey
                  (physAvail - mallocPhysCost authKey.length)
                  (slotsAvail - mallocSlotsCost authKey.length)
                  hsp3a8_nz hsp3a8_al hsp3a8_bnd hsp8_nz hsp8_al hsp8_bnd24
                sym_call hauth_call
                have hs4 := simd_stepN (by assumption) hs3
                refine reaches_unpack_budget_4th fun pa1 sa1 ⟨hpa1, hsa1⟩ => ?_
                simp only [sepConj_assoc]
                sym_bind_regs rbCur
                refine Reaches.mono_pre (by unfold InitInnerFrameSavedOwn; sep_perm)
                  (init_inner_after_auth F K m deps rb rbCur dqKey .b2a authKey extraPre
                    physAvail slotsAvail pa1 sa1 hpl hcode hsp hsp_bound hout_al hout_bnd
                    (by dsimp only [optAllocPhysCost]; simp only [hkz, ↓reduceIte]; omega)
                    (by dsimp only [optAllocSlotsCost]; simp only [hkz, ↓reduceIte]; omega)
                    (by omega) (by omega) (cs_for_after_auth (cur := rbCur) hs4))

end LibsignalBinary.Proofs.Spqr.InitApiInner
