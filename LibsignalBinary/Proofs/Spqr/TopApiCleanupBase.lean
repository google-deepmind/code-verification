/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.Spqr.InitApiInner
import LibsignalBinary.Proofs.Spqr.TopApiSpecs
import LibsignalBinary.Proofs.Spqr.TopApiDefs

/-!
# SPQR v1.6.0 `spqr::recv` Cleanup Shared Helpers & Inner Blocks (`TopApiCleanupBase`)

Shared separation-logic shell forgetters, stack/SIMD combinators, epilogue (`+0x418`), and inner
drop join blocks (`+0x40c`, `+0x404`, `+0x3f0`) for `TopApiCleanup` (**Export 32**, `spqr::recv`)
in ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiCleanupBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs Reaches
  CalleeSavedPreserved StackBelow regsOwn
  ptsTo ptsToU32 ptsToU64 ptsToUninit emp
  Entails sepConj_assoc sepConj_comm sepConj_mono_left sepConj_mono_right
  emp_sepConj
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_intro bupd_mono bupd_frame_r bupd_trans
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem ChainParamsPB ChainPB VersionNegotiationPB PqRatchetState V1State
  recv spqrDeps spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord OptChainParamsPBOwn SpqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok regs_with_sp
  reaches_merge_uninit ofNat64_eq_zero_iff uninit_of_vecHdr24
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus3Word OptPqRatchetInnerPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq sp_off_props)
open LibsignalBinary.Proofs.Spqr.InitApiInner (simd_stepN reaches_unpack_drop_4th)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (RecvFrameSavedOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  RecvEnv OptVnWordOwn reaches_with_pers RecvAt418
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

attribute [local irreducible] recvPhysNeed recvSlotsNeed RecvResultOwn recv

/-! ## 1. Arithmetic, Stack-Budget, SIMD, & `Reaches` Combinators -/

theorem bupd_pair {A A' B B' : SepProp}
    (ha : A ⊢ |==> A') (hb : B ⊢ |==> B') :
    (A ∗ B) ⊢ |==> (A' ∗ B') := by
  refine Entails.trans (sepConj_mono_left B ha) ?_
  refine Entails.trans (bupd_frame_r A' B) ?_
  refine Entails.trans ?_ (Entails.of_eq (bupd_trans (A' ∗ B')))
  apply bupd_mono
  rw [sepConj_comm A' B]
  refine Entails.trans (sepConj_mono_left A' hb) ?_
  refine Entails.trans (bupd_frame_r B' A') ?_
  exact bupd_mono (Entails.of_eq (sepConj_comm B' A'))

theorem reaches_drop_1st {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc R post) : Reaches onExit pc (P ∗ R) post :=
  Reaches.mono_pre (by sep_cancel) hk

theorem reaches_bupd_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ A ∗ R) (hupd : A ⊢ |==> B)
    (hk : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R hupd) (bupd_frame_r B R)))
    hk

theorem reaches_bupd_after2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C1 C2 P A B R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ A ∗ R) (hupd : A ⊢ |==> B)
    (hk : Reaches onExit pc (C1 ∗ C2 ∗ B ∗ R) post) :
    Reaches onExit pc (C1 ∗ C2 ∗ P) post := by
  refine Reaches.bupd_left ?_ hk
  have h1 : P ⊢ |==> (B ∗ R) :=
    Entails.trans hperm (Entails.trans (sepConj_mono_left R hupd) (bupd_frame_r B R))
  rw [sepConj_comm C1 (C2 ∗ P), sepConj_comm C2 P, sepConj_assoc]
  refine Entails.trans (sepConj_mono_left (C2 ∗ C1) h1) ?_
  refine Entails.trans (bupd_frame_r (B ∗ R) (C2 ∗ C1)) ?_
  exact bupd_mono (by sep_perm)

theorem reaches_merge_after2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C1 C2 P R : SepProp} (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R)
    (hk : Reaches onExit pc (C1 ∗ C2 ∗ ptsToUninit addr (m + n) ∗ R) post) :
    Reaches onExit pc (C1 ∗ C2 ∗ P) post :=
  Reaches.mono_pre
    (sepConj_mono_right C1 (sepConj_mono_right C2
      (Entails.trans hperm (by rw [← ptsToUninit_add h]; exact Entails.rfl))))
    hk

theorem slt_one_of_pos {cap : Nat} (h1 : 1 ≤ cap) (hlt : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = false := by
  simp [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat]
  omega

theorem add_three_eq_zero_iff (w : BitVec 64) :
    (w + 3#64 == 0#64) = true ↔ w = nicheMinus3Word := by
  simp only [beq_iff_eq, nicheMinus3Word]
  constructor
  · intro h
    have h' := congrArg (· - 3#64) h
    simpa [BitVec.add_sub_cancel] using h'
  · rintro rfl; rfl

theorem dropOptChainSN_le_frame {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) :
    80 + d.deallocSN ≤ recvStackNeed d - 0x1380 := by
  unfold recvStackNeed
  rw [Nat.add_sub_cancel_left]
  exact Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

theorem deallocSN_le_frame {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) :
    d.deallocSN ≤ recvStackNeed d - 0x1380 :=
  Nat.le_trans (Nat.le_add_left _ 80) (dropOptChainSN_le_frame d)

theorem dropSliceSN_le_frame {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) :
    32 + d.deallocSN ≤ recvStackNeed d - 0x1380 :=
  Nat.le_trans (by omega : 32 + d.deallocSN ≤ 80 + d.deallocSN) (dropOptChainSN_le_frame d)

theorem dropPbInnerSN_le_frame {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrTopApiDeps F K onExit pl ctx m) :
    d.dropPbInnerSN ≤ recvStackNeed d - 0x1380 := by
  unfold recvStackNeed
  rw [Nat.add_sub_cancel_left]
  repeat first
    | exact Nat.le_max_left _ _
    | refine Nat.le_trans ?_ (Nat.le_max_right _ _)

theorem spF_align16 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) :
    (e.rb.sp - 0x1380#64).toNat % 16 = 0 := by
  have h1 := e.hsp
  have h2 := e.hsp_bound
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
  change (e.rb.sp.toNat - 4992) % 16 = 0
  omega

theorem simd_of_steps {rb prev : MachineRegs} (cur : MachineRegs)
    (hp : SimdD8To15Eq rb prev)
    (h8 : cur.simd.v8 = prev.simd.v8 := by rfl) (h9 : cur.simd.v9 = prev.simd.v9 := by rfl)
    (h10 : cur.simd.v10 = prev.simd.v10 := by rfl) (h11 : cur.simd.v11 = prev.simd.v11 := by rfl)
    (h12 : cur.simd.v12 = prev.simd.v12 := by rfl) (h13 : cur.simd.v13 = prev.simd.v13 := by rfl)
    (h14 : cur.simd.v14 = prev.simd.v14 := by rfl) (h15 : cur.simd.v15 = prev.simd.v15 := by rfl) :
    SimdD8To15Eq rb cur :=
  ⟨h8 ▸ hp.d8_eq, h9 ▸ hp.d9_eq, h10 ▸ hp.d10_eq, h11 ▸ hp.d11_eq,
   h12 ▸ hp.d12_eq, h13 ▸ hp.d13_eq, h14 ▸ hp.d14_eq, h15 ▸ hp.d15_eq⟩

theorem simd_of_sym_call {rb prev a b : MachineRegs} (cur : MachineRegs)
    (hp : SimdD8To15Eq rb prev) (hcs : CalleeSavedPreserved a b)
    (ha8 : a.simd.v8 = prev.simd.v8 := by rfl) (ha9 : a.simd.v9 = prev.simd.v9 := by rfl)
    (ha10 : a.simd.v10 = prev.simd.v10 := by rfl) (ha11 : a.simd.v11 = prev.simd.v11 := by rfl)
    (ha12 : a.simd.v12 = prev.simd.v12 := by rfl) (ha13 : a.simd.v13 = prev.simd.v13 := by rfl)
    (ha14 : a.simd.v14 = prev.simd.v14 := by rfl) (ha15 : a.simd.v15 = prev.simd.v15 := by rfl)
    (hc8 : cur.simd.v8 = b.simd.v8 := by rfl) (hc9 : cur.simd.v9 = b.simd.v9 := by rfl)
    (hc10 : cur.simd.v10 = b.simd.v10 := by rfl) (hc11 : cur.simd.v11 = b.simd.v11 := by rfl)
    (hc12 : cur.simd.v12 = b.simd.v12 := by rfl) (hc13 : cur.simd.v13 = b.simd.v13 := by rfl)
    (hc14 : cur.simd.v14 = b.simd.v14 := by rfl) (hc15 : cur.simd.v15 = b.simd.v15 := by rfl) :
    SimdD8To15Eq rb cur :=
  let h := simd_stepN hcs hp ha8 ha9 ha10 ha11 ha12 ha13 ha14 ha15
  ⟨hc8 ▸ h.d8_eq, hc9 ▸ h.d9_eq, hc10 ▸ h.d10_eq, hc11 ▸ h.d11_eq,
   hc12 ▸ h.d12_eq, hc13 ▸ h.d13_eq, hc14 ▸ h.d14_eq, hc15 ▸ h.d15_eq⟩

/-! ## 2. Stack-Slot Shell Forgetters (`VersionNegotiationPB` & `ChainPB`) -/

theorem uninit_of_u64_tail (p w : BitVec 64) {tail : List (BitVec 8)} (sz : Nat)
    (hsz : 8 + tail.length = sz) (hbnd : sz ≤ 2 ^ 64 := by decide) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p sz := by
  have heq : (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) =
      ptsTo p .full (leBytes64 w ++ tail) := by
    rw [ptsTo_append (by simp; omega)]; rfl
  rw [heq]
  have hlen : (leBytes64 w ++ tail).length = sz := by simp; omega
  exact hlen ▸ ptsTo_uninit_of_full p _

theorem uninit_of_optChainParamsPb (p : BitVec 64) (opt : Option ChainParamsPB) :
    OptChainParamsPBOwn p .full opt ⊢ |==> ptsToUninit p 12 := by
  cases opt with
  | none =>
    dsimp only [OptChainParamsPBOwn]
    refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, htail⟩ => ?_
    have heq : (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full tail) =
        ptsTo p .full (leBytes32 0#32 ++ tail) := by
      rw [ptsTo_append (by simp [htail])]; rfl
    rw [heq]
    have hlen : (leBytes32 0#32 ++ tail).length = 12 := by simp [htail]
    exact hlen ▸ ptsTo_uninit_of_full p _
  | some cp =>
    dsimp only [OptChainParamsPBOwn]
    refine pure_sepConj_elim_left fun _ => ?_
    have heq :
        (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full cp.maxJump ∗
          ptsToU32 (p + 8#64) .full cp.maxOooKeys) =
        ptsTo p .full (leBytes32 1#32 ++ leBytes32 cp.maxJump ++ leBytes32 cp.maxOooKeys) := by
      rw [List.append_assoc,
        ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 from rfl,
        ptsTo_append (by simp),
        show BitVec.ofNat 64 (leBytes32 cp.maxJump).length = 4#64 from rfl,
        show (p + 4#64) + 4#64 = p + 8#64 by rw [BitVec.add_assoc]; rfl]
      rfl
    rw [heq]
    have hlen :
        (leBytes32 1#32 ++ leBytes32 cp.maxJump ++ leBytes32 cp.maxOooKeys).length = 12 := by
      simp
    exact hlen ▸ ptsTo_uninit_of_full p _

theorem uninit_of_vn_shell (ptr w0 w1 w2 : BitVec 64)
    (cp : Option ChainParamsPB) (dir minV : BitVec 32) {pad : List (BitVec 8)}
    (hpad : pad.length = 4) :
    (ptsToU64 ptr .full w0 ∗
      ptsToU64 (ptr + 8#64) .full w1 ∗
      ptsToU64 (ptr + 16#64) .full w2 ∗
      OptChainParamsPBOwn (ptr + 24#64) .full cp ∗
      ptsToU32 (ptr + 36#64) .full dir ∗
      ptsToU32 (ptr + 40#64) .full minV ∗
      ptsTo (ptr + 44#64) .full pad) ⊢
    |==> ptsToUninit ptr 0x30 := by
  have htail12 :
      (ptsToU32 (ptr + 36#64) .full dir ∗
        ptsToU32 (ptr + 40#64) .full minV ∗
        ptsTo (ptr + 44#64) .full pad) ⊢
      |==> ptsToUninit (ptr + 36#64) 12 := by
    have heq :
        (ptsToU32 (ptr + 36#64) .full dir ∗
          ptsToU32 (ptr + 40#64) .full minV ∗
          ptsTo (ptr + 44#64) .full pad) =
        ptsTo (ptr + 36#64) .full (leBytes32 dir ++ leBytes32 minV ++ pad) := by
      rw [List.append_assoc,
        ptsTo_append (by simp [hpad]),
        show BitVec.ofNat 64 (leBytes32 dir).length = 4#64 from rfl,
        ptsTo_append (by simp [hpad]),
        show BitVec.ofNat 64 (leBytes32 minV).length = 4#64 from rfl,
        show (ptr + 36#64) + 4#64 = ptr + 40#64 by rw [BitVec.add_assoc]; rfl,
        show (ptr + 40#64) + 4#64 = ptr + 44#64 by rw [BitVec.add_assoc]; rfl]
      rfl
    rw [heq]
    have hlen : (leBytes32 dir ++ leBytes32 minV ++ pad).length = 12 := by simp [hpad]
    exact hlen ▸ ptsTo_uninit_of_full (ptr + 36#64) _
  have hgrp :
      (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗
        ptsToU64 (ptr + 16#64) .full w2 ∗ OptChainParamsPBOwn (ptr + 24#64) .full cp ∗
        ptsToU32 (ptr + 36#64) .full dir ∗ ptsToU32 (ptr + 40#64) .full minV ∗
        ptsTo (ptr + 44#64) .full pad) =
      ((ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗
          ptsToU64 (ptr + 16#64) .full w2) ∗
        (OptChainParamsPBOwn (ptr + 24#64) .full cp ∗
          (ptsToU32 (ptr + 36#64) .full dir ∗ ptsToU32 (ptr + 40#64) .full minV ∗
            ptsTo (ptr + 44#64) .full pad))) := by
    simp only [sepConj_assoc]
  rw [hgrp]
  refine Entails.trans
    (bupd_pair (uninit_of_vecHdr24 ptr w0 w1 w2)
      (bupd_pair (uninit_of_optChainParamsPb (ptr + 24#64) cp) htail12)) ?_
  apply bupd_mono
  have hm1 : (ptsToUninit (ptr + 24#64) 12 ∗ ptsToUninit (ptr + 36#64) 12) =
      ptsToUninit (ptr + 24#64) 24 := by
    rw [show ptr + 36#64 = (ptr + 24#64) + 12#64 by rw [BitVec.add_assoc]; rfl]
    exact (ptsToUninit_add (m := 12) (n := 12) (by decide)).symm
  have hm2 : (ptsToUninit ptr 24 ∗ ptsToUninit (ptr + 24#64) 24) = ptsToUninit ptr 0x30 :=
    (ptsToUninit_add (m := 24) (n := 24) (by decide)).symm
  rw [hm1, hm2]; exact Entails.rfl

theorem uninit_of_chainPb_shell (ptr w3 w4 w5 ep0 ep1 : BitVec 64)
    (cp : Option ChainParamsPB) (dir : BitVec 32) :
    (ptsToUninit ptr 24 ∗
      ptsToU64 (ptr + 0x18#64) .full w3 ∗
      ptsToU64 ((ptr + 0x18#64) + 8#64) .full w4 ∗
      ptsToU64 ((ptr + 0x18#64) + 16#64) .full w5 ∗
      ptsToU64 (ptr + 0x30#64) .full ep0 ∗
      ptsToU64 (ptr + 0x38#64) .full ep1 ∗
      OptChainParamsPBOwn (ptr + 0x40#64) .full cp ∗
      ptsToU32 (ptr + 0x4c#64) .full dir) ⊢
    |==> ptsToUninit ptr 0x50 := by
  have hu16 : (ptsToU64 (ptr + 0x30#64) .full ep0 ∗ ptsToU64 (ptr + 0x38#64) .full ep1) ⊢
      |==> ptsToUninit (ptr + 0x30#64) 16 := by
    have heq : (ptsToU64 (ptr + 0x30#64) .full ep0 ∗ ptsToU64 (ptr + 0x38#64) .full ep1) =
        ptsTo (ptr + 0x30#64) .full (leBytes64 ep0 ++ leBytes64 ep1) := by
      rw [ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 ep0).length = 8#64 from rfl,
        show (ptr + 0x30#64) + 8#64 = ptr + 0x38#64 by rw [BitVec.add_assoc]; rfl]
      rfl
    rw [heq]
    have hlen : (leBytes64 ep0 ++ leBytes64 ep1).length = 16 := by simp
    exact hlen ▸ ptsTo_uninit_of_full (ptr + 0x30#64) _
  have hu4 : ptsToU32 (ptr + 0x4c#64) .full dir ⊢ |==> ptsToUninit (ptr + 0x4c#64) 4 := by
    have hlen : (leBytes32 dir).length = 4 := by simp
    exact hlen ▸ ptsTo_uninit_of_full (ptr + 0x4c#64) _
  have hgrp :
      (ptsToUninit ptr 24 ∗ ptsToU64 (ptr + 0x18#64) .full w3 ∗
        ptsToU64 ((ptr + 0x18#64) + 8#64) .full w4 ∗
        ptsToU64 ((ptr + 0x18#64) + 16#64) .full w5 ∗
        ptsToU64 (ptr + 0x30#64) .full ep0 ∗ ptsToU64 (ptr + 0x38#64) .full ep1 ∗
        OptChainParamsPBOwn (ptr + 0x40#64) .full cp ∗
        ptsToU32 (ptr + 0x4c#64) .full dir) =
      (ptsToUninit ptr 24 ∗
        ((ptsToU64 (ptr + 0x18#64) .full w3 ∗ ptsToU64 ((ptr + 0x18#64) + 8#64) .full w4 ∗
            ptsToU64 ((ptr + 0x18#64) + 16#64) .full w5) ∗
          ((ptsToU64 (ptr + 0x30#64) .full ep0 ∗ ptsToU64 (ptr + 0x38#64) .full ep1) ∗
            (OptChainParamsPBOwn (ptr + 0x40#64) .full cp ∗
              ptsToU32 (ptr + 0x4c#64) .full dir)))) := by
    simp only [sepConj_assoc]
  rw [hgrp]
  refine Entails.trans
    (bupd_pair (bupd_intro _)
      (bupd_pair (uninit_of_vecHdr24 (ptr + 0x18#64) w3 w4 w5)
        (bupd_pair hu16 (bupd_pair (uninit_of_optChainParamsPb (ptr + 0x40#64) cp) hu4)))) ?_
  apply bupd_mono
  have hm1 : (ptsToUninit (ptr + 0x40#64) 12 ∗ ptsToUninit (ptr + 0x4c#64) 4) =
      ptsToUninit (ptr + 0x40#64) 16 := by
    rw [show ptr + 0x4c#64 = (ptr + 0x40#64) + 12#64 by rw [BitVec.add_assoc]; rfl]
    exact (ptsToUninit_add (m := 12) (n := 4) (by decide)).symm
  have hm2 : (ptsToUninit (ptr + 0x30#64) 16 ∗ ptsToUninit (ptr + 0x40#64) 16) =
      ptsToUninit (ptr + 0x30#64) 32 := by
    rw [show ptr + 0x40#64 = (ptr + 0x30#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
    exact (ptsToUninit_add (m := 16) (n := 16) (by decide)).symm
  have hm3 : (ptsToUninit (ptr + 0x18#64) 24 ∗ ptsToUninit (ptr + 0x30#64) 32) =
      ptsToUninit (ptr + 0x18#64) 56 := by
    rw [show ptr + 0x30#64 = (ptr + 0x18#64) + 24#64 by rw [BitVec.add_assoc]; rfl]
    exact (ptsToUninit_add (m := 24) (n := 32) (by decide)).symm
  have hm4 : (ptsToUninit ptr 24 ∗ ptsToUninit (ptr + 0x18#64) 56) = ptsToUninit ptr 0x50 :=
    (ptsToUninit_add (m := 24) (n := 56) (by decide)).symm
  rw [hm1, hm2, hm3, hm4]; exact Entails.rfl

/-! ## 3. Epilogue (`+0x418`) & Shared Inner Drop Blocks (`+0x40c`, `+0x404`, `+0x3f0`) -/

/-- Proves `RecvAt418` (`+0x418..+0x438`: `add sp, #0x1320; ldp x20..x30; ret`). -/
theorem recv_at_418_base {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs) (pa sa : Nat) :
    RecvAt418 e cur pa sa := by
  unfold RecvAt418 RecvEnv.exitPost
  intro hsp hsimd hpa hsa
  refine reaches_with_pers e.hcode ?_
  conv in regsOwn _ => rw [regs_with_sp hsp]
  dsimp only [RecvEnv.spF, RecvFrameSavedOwn]
  simp only [sepConj_assoc]
  have hsp1 : (e.rb.sp - 0x1380#64) + 0x1000#64 + 0x320#64 = e.rb.sp - 0x60#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have h50 : (e.rb.sp - 0x60#64) + 0x50#64 = e.rb.sp - 0x10#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have h40 : (e.rb.sp - 0x60#64) + 0x40#64 = e.rb.sp - 0x20#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have h30 : (e.rb.sp - 0x60#64) + 0x30#64 = e.rb.sp - 0x30#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have h20 : (e.rb.sp - 0x60#64) + 0x20#64 = e.rb.sp - 0x40#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have h10 : (e.rb.sp - 0x60#64) + 0x10#64 = e.rb.sp - 0x50#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have h60 : (e.rb.sp - 0x60#64) + 0x60#64 = e.rb.sp := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hsp_bound := e.hsp_bound
  have hsp_al := e.hsp
  have hd8 := hsimd.d8_eq; have hd9 := hsimd.d9_eq
  have hd10 := hsimd.d10_eq; have hd11 := hsimd.d11_eq
  have hd12 := hsimd.d12_eq; have hd13 := hsimd.d13_eq
  have hd14 := hsimd.d14_eq; have hd15 := hsimd.d15_eq
  sym_steps
  sym_stack_free
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
  sep_cancel

theorem recv_at_40c {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (pb : V1State) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hsimd : SimdD8To15Eq e.rb cur)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x40c#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ptsToUninit e.spF 0x80 ∗
        V1StatePBOwn m.Block (e.spF + 0x80#64) .full pb ∗
        ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
        RecvResultOwn m.Block e.sretPtr .full
          (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  refine reaches_with_pers e.hcode ?_
  conv in regsOwn _ => rw [regs_with_sp hsp]
  obtain ⟨_, _, h80_bnd⟩ :=
    sp_off_props e.rb.sp 0x1380 0x80 0xe0 e.hsp e.hsp_bound (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hsp_al := spF_align16 e
  have hsn := dropPbInnerSN_le_frame d
  have hven := e.hpl.ven_0x414
  have hcall := d.drop_pb_inner_ok (e.spF + 0x80#64) pb pa sa
  dsimp only [RecvEnv.spF, RecvFrameSavedOwn] at hcall ⊢
  simp only [sepConj_assoc]
  sym_steps
  sym_call hcall
  refine reaches_drop_1st ?_
  refine reaches_unpack_drop_4th fun pa_dr hpa_dr => ?_
  simp only [sepConj_assoc]
  sym_bind_regs rbAfter
  refine reaches_merge_uninit ((e.rb.sp - 0x1380#64) + 0x80#64) 0xe0 (0x1320 - 0x160) (by decide)
    (by rw [show ((e.rb.sp - 0x1380#64) + 0x80#64) + 0xe0#64 = (e.rb.sp - 0x1380#64) + 0x160#64
          by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (e.rb.sp - 0x1380#64) 0x80 (0x1320 - 0x80) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  have hsimdAfter : SimdD8To15Eq e.rb rbAfter := simd_of_sym_call rbAfter hsimd ‹_›
  refine Reaches.mono_pre ?_
    (recv_at_418_base e rbAfter pa_dr sa rfl hsimdAfter (by omega) hsa)
  dsimp only [RecvEnv.spF, RecvFrameSavedOwn]
  sep_perm

theorem recv_at_404 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (preInner : Option PqRatchetState.Inner) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hsimd : SimdD8To15Eq e.rb cur)
    (hx26 : cur.x26 = nicheMinus3Word ↔ preInner = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x404#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ptsToUninit e.spF 0x80 ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full preInner ∗
        ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
        RecvResultOwn m.Block e.sretPtr .full
          (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  refine reaches_with_pers e.hcode ?_
  conv in regsOwn _ => rw [regs_with_sp hsp]
  sym_steps to 0x408
  sym_branch hbr
  · have hnone : preInner = none := hx26.mp ((add_three_eq_zero_iff cur.x26).mp hbr)
    subst hnone
    dsimp only [OptPqRatchetInnerPBOwn]
    sym_open_inv as ⟨tail, _, htail⟩
    refine reaches_drop_1st ?_
    sym_bind_regs rbCur
    refine reaches_bupd_after2
      (A := ptsToU64 (e.spF + 0x80#64) .full nicheMinus3Word ∗
        ptsTo ((e.spF + 0x80#64) + 8#64) .full tail)
      (by sep_frame; exact Entails.rfl)
      (uninit_of_u64_tail (e.spF + 0x80#64) nicheMinus3Word 0xe0 (by omega)) ?_
    refine reaches_merge_after2 (e.spF + 0x80#64) 0xe0 (0x1320 - 0x160) (by decide)
      (by rw [show (e.spF + 0x80#64) + 0xe0#64 = e.spF + 0x160#64
            by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_after2 e.spF 0x80 (0x1320 - 0x80) (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (recv_at_418_base e rbCur pa sa rfl (simd_of_steps rbCur hsimd) hpa hsa)
    sep_perm
  · have hne_none : preInner ≠ none :=
      mt hx26.mpr (mt (add_three_eq_zero_iff cur.x26).mpr (by simp [hbr]))
    cases preInner with
    | none => exact absurd rfl hne_none
    | some inn =>
      cases inn with
      | v1 pb =>
        dsimp only [OptPqRatchetInnerPBOwn]
        refine reaches_drop_1st ?_
        sym_bind_regs rbCur
        refine Reaches.mono_pre ?_
          (recv_at_40c e rbCur pb pa sa rfl (simd_of_steps rbCur hsimd) hpa hsa)
        sep_perm

theorem recv_at_3f0 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (pb : ChainPB) (preInner : Option PqRatchetState.Inner) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hsimd : SimdD8To15Eq e.rb cur)
    (hx26 : cur.x26 = nicheMinus3Word ↔ preInner = none)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x3f0#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        ptsToUninit e.spF 0x30 ∗
        ptsToUninit (e.spF + 0x30#64) 24 ∗
        SpqrByteVecOwn m.Block ((e.spF + 0x30#64) + 0x18#64) .full pb.nextRoot ∗
        ptsToU64 ((e.spF + 0x30#64) + 0x30#64) .full pb.currentEpoch ∗
        ptsToU64 ((e.spF + 0x30#64) + 0x38#64) .full pb.sendEpoch ∗
        OptChainParamsPBOwn ((e.spF + 0x30#64) + 0x40#64) .full pb.params ∗
        ptsToU32 ((e.spF + 0x30#64) + 0x4c#64) .full pb.direction ∗
        OptPqRatchetInnerPBOwn m.Block (e.spF + 0x80#64) .full preInner ∗
        ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
        RecvResultOwn m.Block e.sretPtr .full
          (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have ha48 : (e.spF + 0x30#64) + 0x18#64 = e.spF + 0x48#64 := by rw [BitVec.add_assoc]; rfl
  have ha50 : (e.spF + 0x48#64) + 8#64 = e.spF + 0x50#64 := by rw [BitVec.add_assoc]; rfl
  have ha58 : (e.spF + 0x48#64) + 16#64 = e.spF + 0x58#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_al := spF_align16 e
  rw [ha48]
  conv in SpqrByteVecOwn m.Block (e.spF + 0x48#64) .full pb.nextRoot =>
    dsimp only [SpqrByteVecOwn]
  sym_open_inv as ⟨rcap, rbufPtr, _, rlen_le, rcap63, rbuf_nz, rbuf_bnd⟩
  obtain ⟨_, h48_al, h48_bnd⟩ :=
    sp_off_props e.rb.sp 0x1380 0x48 16 e.hsp e.hsp_bound (by decide) (by decide)
      (by decide) (by decide) (by decide)
  obtain ⟨_, h50_al, h50_bnd⟩ :=
    sp_off_props e.rb.sp 0x1380 0x50 8 e.hsp e.hsp_bound (by decide) (by decide)
      (by decide) (by decide) (by decide)
  by_cases hrcap0 : rcap = 0
  · subst hrcap0
    simp only [↓reduceIte, emp_sepConj]
    refine reaches_with_pers e.hcode ?_
    conv in regsOwn _ => rw [regs_with_sp hsp]
    rw [ha50, ha58]
    dsimp only [RecvEnv.spF] at *
    sym_steps to 0x404
    refine reaches_drop_1st ?_
    sym_bind_regs rbCur
    rw [← ha50, ← ha58, ← ha48]
    refine reaches_bupd_in
      (A := ptsToUninit ((e.rb.sp - 0x1380#64) + 0x30#64) 24 ∗
        ptsToU64 (((e.rb.sp - 0x1380#64) + 0x30#64) + 0x18#64) .full (BitVec.ofNat 64 0) ∗
        ptsToU64 ((((e.rb.sp - 0x1380#64) + 0x30#64) + 0x18#64) + 8#64) .full rbufPtr ∗
        ptsToU64 ((((e.rb.sp - 0x1380#64) + 0x30#64) + 0x18#64) + 16#64) .full
          (BitVec.ofNat 64 pb.nextRoot.length) ∗
        ptsToU64 (((e.rb.sp - 0x1380#64) + 0x30#64) + 0x30#64) .full pb.currentEpoch ∗
        ptsToU64 (((e.rb.sp - 0x1380#64) + 0x30#64) + 0x38#64) .full pb.sendEpoch ∗
        OptChainParamsPBOwn (((e.rb.sp - 0x1380#64) + 0x30#64) + 0x40#64) .full pb.params ∗
        ptsToU32 (((e.rb.sp - 0x1380#64) + 0x30#64) + 0x4c#64) .full pb.direction)
      (by sep_frame; exact Entails.rfl)
      (uninit_of_chainPb_shell ((e.rb.sp - 0x1380#64) + 0x30#64) (BitVec.ofNat 64 0) rbufPtr
        (BitVec.ofNat 64 pb.nextRoot.length) pb.currentEpoch pb.sendEpoch pb.params pb.direction) ?_
    refine reaches_merge_uninit (e.rb.sp - 0x1380#64) 0x30 0x50 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (recv_at_404 e rbCur preInner pa sa rfl (simd_of_steps rbCur hsimd) hx26 hpa hsa)
    dsimp only [RecvEnv.spF]
    sep_perm
  · simp only [hrcap0, ↓reduceIte]
    have hnz : (BitVec.ofNat 64 rcap == 0#64) = false :=
      Bool.eq_false_iff.mpr (mt (ofNat64_eq_zero_iff (by omega)).mp hrcap0)
    have hsp_al := spF_align16 e
    have hsn := deallocSN_le_frame d
    have hven := e.hpl.ven_0x400
    refine reaches_with_pers e.hcode ?_
    conv in regsOwn _ => rw [regs_with_sp hsp]
    rw [ha50, ha58]
    dsimp only [RecvEnv.spF, RecvFrameSavedOwn] at *
    simp only [sepConj_assoc]
    sym_steps
    refine reaches_bupd_after2 (A := ptsTo rbufPtr .full pb.nextRoot)
      (by sep_frame; exact Entails.rfl)
      (ptsTo_uninit_of_full rbufPtr pb.nextRoot) ?_
    refine reaches_merge_after2 rbufPtr pb.nextRoot.length (rcap - pb.nextRoot.length) (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    rw [show pb.nextRoot.length + (rcap - pb.nextRoot.length) = rcap from by omega]
    have hdealloc := dealloc_no_refund_ok m rbufPtr rcap pa sa d.deallocSN d.dealloc_ok
    sym_call hdealloc
    refine reaches_drop_1st ?_
    sym_bind_regs rbCur
    rw [← ha50, ← ha58, ← ha48]
    refine reaches_bupd_after2
      (A := ptsToUninit ((e.rb.sp - 0x1380#64) + 0x30#64) 24 ∗
        ptsToU64 (((e.rb.sp - 0x1380#64) + 0x30#64) + 0x18#64) .full (BitVec.ofNat 64 rcap) ∗
        ptsToU64 ((((e.rb.sp - 0x1380#64) + 0x30#64) + 0x18#64) + 8#64) .full rbufPtr ∗
        ptsToU64 ((((e.rb.sp - 0x1380#64) + 0x30#64) + 0x18#64) + 16#64) .full
          (BitVec.ofNat 64 pb.nextRoot.length) ∗
        ptsToU64 (((e.rb.sp - 0x1380#64) + 0x30#64) + 0x30#64) .full pb.currentEpoch ∗
        ptsToU64 (((e.rb.sp - 0x1380#64) + 0x30#64) + 0x38#64) .full pb.sendEpoch ∗
        OptChainParamsPBOwn (((e.rb.sp - 0x1380#64) + 0x30#64) + 0x40#64) .full pb.params ∗
        ptsToU32 (((e.rb.sp - 0x1380#64) + 0x30#64) + 0x4c#64) .full pb.direction)
      (by sep_frame; exact Entails.rfl)
      (uninit_of_chainPb_shell ((e.rb.sp - 0x1380#64) + 0x30#64) (BitVec.ofNat 64 rcap) rbufPtr
        (BitVec.ofNat 64 pb.nextRoot.length) pb.currentEpoch pb.sendEpoch pb.params pb.direction) ?_
    refine reaches_merge_after2 (e.rb.sp - 0x1380#64) 0x30 0x50 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    have hsimdCur : SimdD8To15Eq e.rb rbCur := simd_of_sym_call rbCur hsimd ‹_›
    refine Reaches.mono_pre ?_
      (recv_at_404 e rbCur preInner pa sa rfl hsimdCur hx26 hpa hsa)
    dsimp only [RecvEnv.spF, RecvFrameSavedOwn]
    sep_perm

end LibsignalBinary.Proofs.Spqr.TopApiCleanupBase
