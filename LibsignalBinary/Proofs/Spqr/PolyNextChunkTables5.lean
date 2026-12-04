/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` Basis Case `N = 5` (`PolyNextChunkTables5`)

Verifies the inline `N = 5` Lagrange basis construction (`0x0860 .. 0x0998 -> 0x0ae8`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkTables5

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_emp sepConj_elim_right sepConj_mono_left sepConj_mono_right pers_dup
  ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_extract_slice)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (GF16 PolyConst PolyEncoder constPolysToPolys)
open LibsignalBinary.Proofs.Spqr.Defs (gf16ListLeBytes ptListLeBytes PolySliceOwn)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderNextChunkAtom SpqrPolyExtDeps)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  cp5Polys completeBasisPolys enumeratePts_length SpqrPolyNextChunkPlacement d11To15
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (ptsTo_u64_pair)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall (
  basisMaxPhysCost basisMaxSlotsCost polyOwn_of_exact LagrangeSumGoal
  reaches_pull_alloc4 X29SimdPres reaches_x29SimdPres pure_alloc_const norm_x0_x1
)
open LibsignalBinary.Generated.Spqr (lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom)

section CaseN5
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl)

set_option hygiene false in
local macro "shim_alloc_fixed" pId:ident "," hneId:ident "," hbndId:ident ","
    off1:num "," off2:num "," sz:num "," al:num "," pCur:term "," sCur:term : tactic => `(tactic| (
  have _v1 := hpl.ven_next_chunk $off1 (by decide)
  have _v2 := hpl.ven_next_chunk $off2 (by decide)
  sym_call hdeps.shim_ok
  refine reaches_x29SimdPres hpres ‹CalleeSavedPreserved _ _› fun hpres => ?_
  clear ‹CalleeSavedPreserved _ _›
  sym_steps
  refine norm_x0_x1 (x0' := BitVec.ofNat 64 $sz) (x1' := BitVec.ofNat 64 $al) rfl rfl ?_
  have _hp := pure_alloc_const $sz $al $pCur $sCur (by decide) (by omega) (by omega)
  have hall := hdeps.alloc_ok $pCur $sCur
  sym_call hall
  refine reaches_x29SimdPres hpres ‹CalleeSavedPreserved _ _› fun hpres => ?_
  clear ‹CalleeSavedPreserved _ _›
  refine reaches_pull_alloc4 fun $pId _heq ⟨$hneId, _hal16, _, hbnd_raw⟩ => ?_
  rw [_heq] at *; clear _heq
  have _hsz : (BitVec.ofNat 64 $sz).toNat = $sz := rfl
  try rw [_hsz] at hbnd_raw
  try rw [_hsz]
  clear _hsz
  have $hbndId : ($pId).toNat + $sz ≤ 2 ^ 64 := (by omega)
  clear hbnd_raw))

private abbrev atom191 := lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom

private theorem ro191_u64 (pl : LinkPlacement) (off : Nat) (w : BitVec 64)
    (hsub : off + 8 ≤ atom191.size := by decide)
    (hbs : (atom191.bytes.drop off).take 8 = leBytes64 w := by decide) :
    RODataAtomLoaded atom191 pl ⊢ ptsToU64 (pl.atomAddr atom191.id + BitVec.ofNat 64 off) .discarded w := by
  have hex := roDataAtomLoaded_extract_slice (atom := atom191) (pl := pl) (off := off) (len := 8) hsub rfl rfl
  rw [hbs] at hex; exact hex

private theorem drop_ro_7th {A B C D E F ro rest : SepProp} :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ ro ∗ rest) ⊢ (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ rest) :=
  Entails.trans (by sep_perm) (sepConj_elim_right ro _)

set_option maxHeartbeats 400000 in
private theorem basis_case_n5_r45 {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr polysPtr r0 r1 r2 r3 : BitVec 64) (ys : List GF16)
    (j physAt584 slotsAt584 : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn5 : ys.length = 5) (hsp_align : sp'.toNat % 16 = 0)
    (hphys : basisMaxPhysCost ys.length ≤ physAt584)
    (hslots : basisMaxSlotsCost ys.length ≤ slotsAt584)
    (hp_ne : polysPtr ≠ 0#64) (hp_al8 : polysPtr.toNat % 8 = 0) (hp_bnd : polysPtr.toNat + 120 ≤ 2 ^ 64)
    (hr0_ne : r0 ≠ 0#64) (hr0_al2 : r0.toNat % 2 = 0) (hr0_bnd : r0.toNat + 10 ≤ 2 ^ 64)
    (hr1_ne : r1 ≠ 0#64) (hr1_al2 : r1.toNat % 2 = 0) (hr1_bnd : r1.toNat + 10 ≤ 2 ^ 64)
    (hr2_ne : r2 ≠ 0#64) (hr2_al2 : r2.toNat % 2 = 0) (hr2_bnd : r2.toNat + 10 ≤ 2 ^ 64)
    (hr3_ne : r3 ≠ 0#64) (hr3_al2 : r3.toNat % 2 = 0) (hr3_bnd : r3.toNat + 10 ≤ 2 ^ 64)
    (hsp_c : rb.sp = sp') (hx19 : rb.x19 = 5#64) (hx21 : rb.x21 = polysPtr)
    (hx24 : rb.x24 = 5#64) (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hpres0 : X29SimdPres rb0 rb)
    (hk_sum : LagrangeSumGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0 frameR postGoal) :
    let pR4 := physAt584 - mallocPhysCost 120 - 4 * mallocPhysCost 10
    let sR4 := slotsAt584 - mallocSlotsCost 120 - 4 * mallocSlotsCost 10
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x94c)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗ ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsTo polysPtr .full (leBytes64 5#64 ++ leBytes64 r0) ∗
       ptsTo (polysPtr + 0x10#64) .full (leBytes64 5#64) ∗
       ptsTo (polysPtr + 0x18#64) .full (leBytes64 5#64 ++ leBytes64 r1) ∗
       ptsTo (polysPtr + 0x28#64) .full (leBytes64 5#64) ∗
       ptsTo (polysPtr + 0x30#64) .full (leBytes64 5#64 ++ leBytes64 r2) ∗
       ptsTo (polysPtr + 0x40#64) .full (leBytes64 5#64) ∗
       ptsTo (polysPtr + 0x48#64) .full (leBytes64 5#64 ++ leBytes64 r3) ∗
       ptsTo (polysPtr + 0x58#64) .full (leBytes64 5#64) ∗
       ptsToUninit (polysPtr + 0x60#64) 16 ∗ ptsToUninit (polysPtr + 0x70#64) 8 ∗
       m.Block polysPtr 120 ∗
       ptsTo r0 .full (gf16ListLeBytes [⟨0x0001#16⟩, ⟨0xb405#16⟩, ⟨0x9605#16⟩, ⟨0x7803#16⟩, ⟨0x5a02#16⟩]) ∗ m.Block r0 10 ∗
       ptsTo r1 .full (gf16ListLeBytes [⟨0x0000#16⟩, ⟨0x5003#16⟩, ⟨0xc007#16⟩, ⟨0x7803#16⟩, ⟨0xe806#16⟩]) ∗ m.Block r1 10 ∗
       ptsTo r2 .full (gf16ListLeBytes [⟨0x0000#16⟩, ⟨0xf006#16⟩, ⟨0x1400#16⟩, ⟨0x7803#16⟩, ⟨0x9c05#16⟩]) ∗ m.Block r2 10 ∗
       ptsTo r3 .full (gf16ListLeBytes [⟨0x0000#16⟩, ⟨0x9b68#16⟩, ⟨0xf006#16⟩, ⟨0x7803#16⟩, ⟨0x136d#16⟩]) ∗ m.Block r3 10 ∗
       m.Heap pR4 sR4 ∗ frameR) postGoal := by
  intro pR4 sR4
  have hrb : rb = { rb with sp := sp', x19 := 5#64, x21 := polysPtr, x24 := 5#64, x27 := 24#64, x28 := ptVecPtr } := by
    clear hpres0; cases rb; simp_all
  rw [hrb]; clear hrb hsp_c hx19 hx21 hx24 hx27 hx28
  have hpres : X29SimdPres rb0 { rb with sp := sp', x19 := 5#64, x21 := polysPtr, x24 := 5#64, x27 := 24#64, x28 := ptVecPtr } :=
    hpres0.congr
  have hcostP : mallocPhysCost 120 + 6 * mallocPhysCost 10 ≤ basisMaxPhysCost ys.length := by
    rw [hn5]; dsimp [basisMaxPhysCost]; omega
  have hcostS : mallocSlotsCost 120 + 6 * mallocSlotsCost 10 ≤ basisMaxSlotsCost ys.length := by
    rw [hn5]; dsimp [basisMaxSlotsCost]; omega
  shim_alloc_fixed r4, hr4_ne, hr4_bnd, 0x94c, 0x958, 10, 2, pR4, sR4
  sym_branch hbr_o5; · exfalso; simp at hbr_o5; exact hr4_ne hbr_o5
  rw [show ptsToUninit r4 10 = (ptsToUninit r4 8 ∗ ptsToUninit (r4 + 8#64) 2) by exact ptsToUninit_add (m := 8) (n := 2) (by decide)]; sym_steps
  let pR5 := pR4 - mallocPhysCost 10; let sR5 := sR4 - mallocSlotsCost 10
  shim_alloc_fixed outBufPtr, hout_ne, hout_bnd, 0x984, 0x990, 10, 2, pR5, sR5
  sym_branch hbr_ok
  · have hbasis5 : completeBasisPolys (PolyEncoder.enumeratePts 0 ys) = constPolysToPolys cp5Polys := by
      unfold completeBasisPolys; rw [enumeratePts_length, hn5]; rfl
    have hrow4 : (ptsTo r4 .full (leBytes64 0x0000b2048f680000#64) ∗ ptsTo (r4 + 8#64) .full (leBytes16 0x3d6c#16)) =
        ptsTo r4 .full (gf16ListLeBytes [⟨0x0000#16⟩, ⟨0x8f68#16⟩, ⟨0xb204#16⟩, ⟨0x0000#16⟩, ⟨0x3d6c#16⟩]) := by
      have h := ptsTo_append (addr := r4) (dq := .full) (bs1 := leBytes64 0x0000b2048f680000#64) (bs2 := leBytes16 0x3d6c#16) (by decide)
      exact h.symm.trans (congrArg (ptsTo r4 .full) rfl)
    have hsb (off : Nat) (ho : off + 24 ≤ 120 := by decide) :
        (polysPtr + BitVec.ofNat 64 off).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
    have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
    refine reaches_perm_from_2nd
      (hk_sum polysPtr outBufPtr _ (by omega) hp_ne hp_al8 (by rw [hn5]; exact hp_bnd)
        hout_ne (by omega) (by rw [hn5]; exact hout_bnd)
        rfl hpres.x29 rfl (by rw [hn5]; rfl) rfl (by rw [hn5]) rfl rfl
        hpres.d9 hpres.d10 hpres.d11) ?_
    rw [hbasis5, show 24 * ys.length = 120 by rw [hn5], show 2 * ys.length = 10 by rw [hn5]]
    dsimp only [constPolysToPolys, cp5Polys, List.map, PolyConst.toPoly, PolySliceOwn]
    simp only [BitVec.add_assoc, ptsTo_u64_pair, hu64, sepConj_emp]
    sep_rw [hrow4]
    have hp0 := polyOwn_of_exact m.Block polysPtr r0 ⟨[⟨0x0001#16⟩, ⟨0xb405#16⟩, ⟨0x9605#16⟩, ⟨0x7803#16⟩, ⟨0x5a02#16⟩]⟩ 5
      rfl (by decide) (by decide) (by omega) hr0_ne hr0_al2 hr0_bnd
    have hp1 := polyOwn_of_exact m.Block (polysPtr + 0x18#64) r1 ⟨[⟨0x0000#16⟩, ⟨0x5003#16⟩, ⟨0xc007#16⟩, ⟨0x7803#16⟩, ⟨0xe806#16⟩]⟩ 5
      rfl (by decide) (by decide) (hsb 0x18) hr1_ne hr1_al2 hr1_bnd
    have hp2 := polyOwn_of_exact m.Block (polysPtr + 0x30#64) r2 ⟨[⟨0x0000#16⟩, ⟨0xf006#16⟩, ⟨0x1400#16⟩, ⟨0x7803#16⟩, ⟨0x9c05#16⟩]⟩ 5
      rfl (by decide) (by decide) (hsb 0x30) hr2_ne hr2_al2 hr2_bnd
    have hp3 := polyOwn_of_exact m.Block (polysPtr + 0x48#64) r3 ⟨[⟨0x0000#16⟩, ⟨0x9b68#16⟩, ⟨0xf006#16⟩, ⟨0x7803#16⟩, ⟨0x136d#16⟩]⟩ 5
      rfl (by decide) (by decide) (hsb 0x48) hr3_ne hr3_al2 hr3_bnd
    have hp4 := polyOwn_of_exact m.Block (polysPtr + 0x60#64) r4 ⟨[⟨0x0000#16⟩, ⟨0x8f68#16⟩, ⟨0xb204#16⟩, ⟨0x0000#16⟩, ⟨0x3d6c#16⟩]⟩ 5
      rfl (by decide) (by decide) (hsb 0x60) hr4_ne (by omega) hr4_bnd
    simp only [BitVec.add_assoc] at hp1 hp2 hp3 hp4
    sep_rw [hp0]; sep_rw [hp1]; sep_rw [hp2]; sep_rw [hp3]; sep_rw [hp4]
    sep_rw [m.Heap_mono (show physAt584 - basisMaxPhysCost ys.length ≤ pR5 - mallocPhysCost 10 by
                          dsimp [pR5, pR4]; omega)
                        (show slotsAt584 - basisMaxSlotsCost ys.length ≤ sR5 - mallocSlotsCost 10 by
                          dsimp [sR5, sR4]; omega)]
    sep_perm
  · exfalso; simp [hout_ne] at hbr_ok

set_option maxHeartbeats 400000 in
private theorem basis_case_n5_r23 {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hro191 : ctx ⊢ RODataAtomLoaded atom191 pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr polysPtr r0 r1 : BitVec 64) (ys : List GF16)
    (j physAt584 slotsAt584 : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn5 : ys.length = 5) (hsp_align : sp'.toNat % 16 = 0)
    (hphys : basisMaxPhysCost ys.length ≤ physAt584)
    (hslots : basisMaxSlotsCost ys.length ≤ slotsAt584)
    (hp_ne : polysPtr ≠ 0#64) (hp_al8 : polysPtr.toNat % 8 = 0) (hp_bnd : polysPtr.toNat + 120 ≤ 2 ^ 64)
    (hr0_ne : r0 ≠ 0#64) (hr0_al2 : r0.toNat % 2 = 0) (hr0_bnd : r0.toNat + 10 ≤ 2 ^ 64)
    (hr1_ne : r1 ≠ 0#64) (hr1_al2 : r1.toNat % 2 = 0) (hr1_bnd : r1.toNat + 10 ≤ 2 ^ 64)
    (hsp_c : rb.sp = sp') (hx19 : rb.x19 = 5#64) (hx21 : rb.x21 = polysPtr)
    (hx24 : rb.x24 = 5#64) (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hpres0 : X29SimdPres rb0 rb)
    (hk_sum : LagrangeSumGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0 frameR postGoal) :
    let pR2 := physAt584 - mallocPhysCost 120 - 2 * mallocPhysCost 10
    let sR2 := slotsAt584 - mallocSlotsCost 120 - 2 * mallocSlotsCost 10
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x8e4)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗ ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsTo polysPtr .full (leBytes64 5#64 ++ leBytes64 r0) ∗
       ptsTo (polysPtr + 0x10#64) .full (leBytes64 5#64) ∗
       ptsTo (polysPtr + 0x18#64) .full (leBytes64 5#64 ++ leBytes64 r1) ∗
       ptsTo (polysPtr + 0x28#64) .full (leBytes64 5#64) ∗
       ptsToUninit (polysPtr + 0x30#64) 16 ∗ ptsToUninit (polysPtr + 0x40#64) 8 ∗
       ptsToUninit (polysPtr + 0x48#64) 16 ∗ ptsToUninit (polysPtr + 0x58#64) 8 ∗
       ptsToUninit (polysPtr + 0x60#64) 16 ∗ ptsToUninit (polysPtr + 0x70#64) 8 ∗
       m.Block polysPtr 120 ∗
       ptsTo r0 .full (gf16ListLeBytes [⟨0x0001#16⟩, ⟨0xb405#16⟩, ⟨0x9605#16⟩, ⟨0x7803#16⟩, ⟨0x5a02#16⟩]) ∗ m.Block r0 10 ∗
       ptsTo r1 .full (gf16ListLeBytes [⟨0x0000#16⟩, ⟨0x5003#16⟩, ⟨0xc007#16⟩, ⟨0x7803#16⟩, ⟨0xe806#16⟩]) ∗ m.Block r1 10 ∗
       m.Heap pR2 sR2 ∗ frameR) postGoal := by
  intro pR2 sR2
  have hd2 : ctx ⊢ ctx ∗ ptsToU64 (pl.atomAddr atom191.id + 0x14#64) .discarded 0x78031400f0060000#64 :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans hro191 (ro191_u64 pl 20 0x78031400f0060000#64)))
  have hd3 : ctx ⊢ ctx ∗ ptsToU64 (pl.atomAddr atom191.id + 0x1e#64) .discarded 0x7803f0069b680000#64 :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans hro191 (ro191_u64 pl 30 0x7803f0069b680000#64)))
  have hrb : rb = { rb with sp := sp', x19 := 5#64, x21 := polysPtr, x24 := 5#64, x27 := 24#64, x28 := ptVecPtr } := by
    clear hpres0; cases rb; simp_all
  rw [hrb]; clear hrb hsp_c hx19 hx21 hx24 hx27 hx28
  have hpres : X29SimdPres rb0 { rb with sp := sp', x19 := 5#64, x21 := polysPtr, x24 := 5#64, x27 := 24#64, x28 := ptVecPtr } :=
    hpres0.congr
  have hcostP : mallocPhysCost 120 + 6 * mallocPhysCost 10 ≤ basisMaxPhysCost ys.length := by
    rw [hn5]; dsimp [basisMaxPhysCost]; omega
  have hcostS : mallocSlotsCost 120 + 6 * mallocSlotsCost 10 ≤ basisMaxSlotsCost ys.length := by
    rw [hn5]; dsimp [basisMaxSlotsCost]; omega
  shim_alloc_fixed r2, hr2_ne, hr2_bnd, 0x8e4, 0x8f0, 10, 2, pR2, sR2
  sym_branch hbr_o3; · exfalso; simp at hbr_o3; exact hr2_ne hbr_o3
  rw [show ptsToUninit r2 10 = (ptsToUninit r2 8 ∗ ptsToUninit (r2 + 8#64) 2) by exact ptsToUninit_add (m := 8) (n := 2) (by decide)]
  refine Reaches.mono_pre (sepConj_mono_left _ hd2) ?_; rw [sepConj_assoc]; sym_steps
  refine Reaches.mono_pre drop_ro_7th ?_
  let pR3 := pR2 - mallocPhysCost 10; let sR3 := sR2 - mallocSlotsCost 10
  shim_alloc_fixed r3, hr3_ne, hr3_bnd, 0x918, 0x924, 10, 2, pR3, sR3
  sym_branch hbr_o4; · exfalso; simp at hbr_o4; exact hr3_ne hbr_o4
  rw [show ptsToUninit r3 10 = (ptsToUninit r3 8 ∗ ptsToUninit (r3 + 8#64) 2) by exact ptsToUninit_add (m := 8) (n := 2) (by decide)]
  refine Reaches.mono_pre (sepConj_mono_left _ hd3) ?_; rw [sepConj_assoc]; sym_steps
  refine Reaches.mono_pre drop_ro_7th ?_
  have hrow2 : (ptsTo r2 .full (leBytes64 0x78031400f0060000#64) ∗ ptsTo (r2 + 8#64) .full (leBytes16 0x9c05#16)) =
      ptsTo r2 .full (gf16ListLeBytes [⟨0x0000#16⟩, ⟨0xf006#16⟩, ⟨0x1400#16⟩, ⟨0x7803#16⟩, ⟨0x9c05#16⟩]) := by
    have h := ptsTo_append (addr := r2) (dq := .full) (bs1 := leBytes64 0x78031400f0060000#64) (bs2 := leBytes16 0x9c05#16) (by decide)
    exact h.symm.trans (congrArg (ptsTo r2 .full) rfl)
  have hrow3 : (ptsTo r3 .full (leBytes64 0x7803f0069b680000#64) ∗ ptsTo (r3 + 8#64) .full (leBytes16 0x136d#16)) =
      ptsTo r3 .full (gf16ListLeBytes [⟨0x0000#16⟩, ⟨0x9b68#16⟩, ⟨0xf006#16⟩, ⟨0x7803#16⟩, ⟨0x136d#16⟩]) := by
    have h := ptsTo_append (addr := r3) (dq := .full) (bs1 := leBytes64 0x7803f0069b680000#64) (bs2 := leBytes16 0x136d#16) (by decide)
    exact h.symm.trans (congrArg (ptsTo r3 .full) rfl)
  refine reaches_perm_from_2nd
    (basis_case_n5_r45 m hpl hcode hdeps sp' ptVecPtr polysPtr r0 r1 r2 r3 ys j physAt584 slotsAt584
      rb0 _ frameR postGoal hn5 hsp_align hphys hslots
      hp_ne hp_al8 hp_bnd hr0_ne hr0_al2 hr0_bnd hr1_ne hr1_al2 hr1_bnd
      hr2_ne (by omega) hr2_bnd hr3_ne (by omega) hr3_bnd
      rfl rfl rfl rfl rfl rfl hpres.congr hk_sum) ?_
  rw [show pR3 - mallocPhysCost 10 = physAt584 - mallocPhysCost 120 - 4 * mallocPhysCost 10 by dsimp [pR3, pR2]; omega,
      show sR3 - mallocSlotsCost 10 = slotsAt584 - mallocSlotsCost 120 - 4 * mallocSlotsCost 10 by dsimp [sR3, sR2]; omega]
  sep_rw [hrow2]; sep_rw [hrow3]; sep_perm

set_option maxHeartbeats 400000 in
/-- `N = 5` basis path (`0x0860 .. 0x0998 -> 0x0ae8`). -/
theorem basis_case_n5 {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hro191 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr : BitVec 64) (ys : List GF16) (j physAt584 slotsAt584 : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn5 : ys.length = 5) (hsp_align : sp'.toNat % 16 = 0)
    (hphys : basisMaxPhysCost ys.length ≤ physAt584) (hslots : basisMaxSlotsCost ys.length ≤ slotsAt584)
    (hsp_c : rb.sp = sp') (hx29 : rb.x29 = rb0.x29)
    (hx24 : rb.x24 = BitVec.ofNat 64 ys.length) (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hv9 : rb.simd.v9.truncate 64 = 0x0003000200010000#64)
    (hv10 : rb.simd.v10.truncate 64 = 0x0004000400040004#64) (hd11 : d11To15 rb = d11To15 rb0)
    (hk_sum : LagrangeSumGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0 frameR postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x860)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗ ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       m.Heap physAt584 slotsAt584 ∗ frameR) postGoal := by
  have hd0 : ctx ⊢ ctx ∗ ptsToU64 (pl.atomAddr atom191.id) .discarded 0x78039605b4050001#64 := by
    have h := Entails.trans hro191 (ro191_u64 pl 0 0x78039605b4050001#64)
    rw [BitVec.add_zero] at h
    exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ h)
  have hd1 : ctx ⊢ ctx ∗ ptsToU64 (pl.atomAddr atom191.id + 0xa#64) .discarded 0x7803c00750030000#64 :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right _ (Entails.trans hro191 (ro191_u64 pl 10 0x7803c00750030000#64)))
  have hrb : rb = { rb with sp := sp', x24 := 5#64, x27 := 24#64, x28 := ptVecPtr } := by
    rw [hn5] at hx24; clear hv9 hv10 hd11 hx29; cases rb; simp_all
  rw [hrb]; clear hrb hsp_c hx24 hx27 hx28
  have hpres : X29SimdPres rb0 { rb with sp := sp', x24 := 5#64, x27 := 24#64, x28 := ptVecPtr } :=
    ⟨hx29, hv9, hv10, hd11⟩
  have hcostP : mallocPhysCost 120 + 6 * mallocPhysCost 10 ≤ basisMaxPhysCost ys.length := by
    rw [hn5]; dsimp [basisMaxPhysCost]; omega
  have hcostS : mallocSlotsCost 120 + 6 * mallocSlotsCost 10 ≤ basisMaxSlotsCost ys.length := by
    rw [hn5]; dsimp [basisMaxSlotsCost]; omega
  shim_alloc_fixed polysPtr, hp_ne, hp_bnd, 0x860, 0x86c, 120, 8, physAt584, slotsAt584
  sym_branch hbr_o0; · exfalso; simp at hbr_o0; exact hp_ne hbr_o0
  have hp120_split : ptsToUninit polysPtr 120 =
      (ptsToUninit polysPtr 16 ∗ ptsToUninit (polysPtr + 0x10#64) 8 ∗
       ptsToUninit (polysPtr + 0x18#64) 16 ∗ ptsToUninit (polysPtr + 0x28#64) 8 ∗
       ptsToUninit (polysPtr + 0x30#64) 16 ∗ ptsToUninit (polysPtr + 0x40#64) 8 ∗
       ptsToUninit (polysPtr + 0x48#64) 16 ∗ ptsToUninit (polysPtr + 0x58#64) 8 ∗
       ptsToUninit (polysPtr + 0x60#64) 16 ∗ ptsToUninit (polysPtr + 0x70#64) 8) := by
    rw [show (120 : Nat) = 16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + 8)))))))) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hp120_split]; sym_steps
  let pR0 := physAt584 - mallocPhysCost 120; let sR0 := slotsAt584 - mallocSlotsCost 120
  shim_alloc_fixed r0, hr0_ne, hr0_bnd, 0x878, 0x884, 10, 2, pR0, sR0
  sym_steps; sym_branch hbr_o1; · exfalso; simp at hbr_o1; exact hr0_ne hbr_o1
  rw [show ptsToUninit r0 10 = (ptsToUninit r0 8 ∗ ptsToUninit (r0 + 8#64) 2) by exact ptsToUninit_add (m := 8) (n := 2) (by decide)]
  refine Reaches.mono_pre (sepConj_mono_left _ hd0) ?_; rw [sepConj_assoc]; sym_steps
  refine Reaches.mono_pre drop_ro_7th ?_
  let pR1 := pR0 - mallocPhysCost 10; let sR1 := sR0 - mallocSlotsCost 10
  shim_alloc_fixed r1, hr1_ne, hr1_bnd, 0x8b0, 0x8bc, 10, 2, pR1, sR1
  sym_branch hbr_o2; · exfalso; simp at hbr_o2; exact hr1_ne hbr_o2
  rw [show ptsToUninit r1 10 = (ptsToUninit r1 8 ∗ ptsToUninit (r1 + 8#64) 2) by exact ptsToUninit_add (m := 8) (n := 2) (by decide)]
  refine Reaches.mono_pre (sepConj_mono_left _ hd1) ?_; rw [sepConj_assoc]; sym_steps
  refine Reaches.mono_pre drop_ro_7th ?_
  have hrow0 : (ptsTo r0 .full (leBytes64 0x78039605b4050001#64) ∗ ptsTo (r0 + 8#64) .full (leBytes16 0x5a02#16)) =
      ptsTo r0 .full (gf16ListLeBytes [⟨0x0001#16⟩, ⟨0xb405#16⟩, ⟨0x9605#16⟩, ⟨0x7803#16⟩, ⟨0x5a02#16⟩]) := by
    have h := ptsTo_append (addr := r0) (dq := .full) (bs1 := leBytes64 0x78039605b4050001#64) (bs2 := leBytes16 0x5a02#16) (by decide)
    exact h.symm.trans (congrArg (ptsTo r0 .full) rfl)
  have hrow1 : (ptsTo r1 .full (leBytes64 0x7803c00750030000#64) ∗ ptsTo (r1 + 8#64) .full (leBytes16 0xe806#16)) =
      ptsTo r1 .full (gf16ListLeBytes [⟨0x0000#16⟩, ⟨0x5003#16⟩, ⟨0xc007#16⟩, ⟨0x7803#16⟩, ⟨0xe806#16⟩]) := by
    have h := ptsTo_append (addr := r1) (dq := .full) (bs1 := leBytes64 0x7803c00750030000#64) (bs2 := leBytes16 0xe806#16) (by decide)
    exact h.symm.trans (congrArg (ptsTo r1 .full) rfl)
  refine reaches_perm_from_2nd
    (basis_case_n5_r23 m hpl hcode hro191 hdeps sp' ptVecPtr polysPtr r0 r1 ys j physAt584 slotsAt584
      rb0 _ frameR postGoal hn5 hsp_align hphys hslots
      hp_ne (by omega) hp_bnd hr0_ne (by omega) hr0_bnd hr1_ne (by omega) hr1_bnd
      rfl rfl rfl rfl rfl rfl hpres.congr hk_sum) ?_
  rw [show pR1 - mallocPhysCost 10 = physAt584 - mallocPhysCost 120 - 2 * mallocPhysCost 10 by dsimp [pR1, pR0]; omega,
      show sR1 - mallocSlotsCost 10 = slotsAt584 - mallocSlotsCost 120 - 2 * mallocSlotsCost 10 by dsimp [sR1, sR0]; omega]
  sep_rw [hrow0]; sep_rw [hrow1]; sep_perm

end CaseN5

end LibsignalBinary.Proofs.Spqr.PolyNextChunkTables5
