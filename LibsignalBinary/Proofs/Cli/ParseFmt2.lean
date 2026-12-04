/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# Minimal-Context `do_reserve_and_handle` & `stores::decimal` (`Cli.ParseFmt2`)

Proves `0-sorry` layout-independent contracts for `LibsignalBinary`:
1. `cli_do_reserve_fresh_code_ok` & `cli_do_reserve_grow_code_ok` under minimal `CodeAtomLoaded` hyps,
2. `stores_decimal_code_ok`, `stores_decimal_atom_ok`, & `stores_decimal_stores_atom_ok` (`48i`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseFmt2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Entails Reaches ptsTo ptsToU64 ptsToUninit ptsTo_append
  ptsToUninit_add ptsTo_uninit_of_full bupd_intro bupd_frame_r sepExists_intro sepExists_elim
  sepConj_mono_left pure_sepConj_elim_left pure_sepConj_intro_left regsOwn)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RelocSite)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustAllocSym rustReallocSym rustNoAllocShimSym rustNoAllocShimSpec_frameX16
  rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 rdlReallocGrowSpec rawVecGrowCapGen
  doReserveFreshSpec doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30 doReserveGrowSpec
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30 do_reserve_fresh_atom_ok do_reserve_grow_atom_ok)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.IoDefs (IO_STEP_PHYS IO_STEP_SLOTS mallocSlotsCost_le_io_step reallocSlotsCost_le_io_step reaches_inspect_regs)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes decimalBytes_le_nine decimalBytes_gt_nine decimalBytes_length_le_of_lt_pow10 CliParsePlacement CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECIMAL_PHYS DECIMAL_SLOTS decimalSpec)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresLoadedCtx CliStoresCodeCtxPart1)
open LibsignalBinary.Generated.Cli (
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom)

attribute [local simp] rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16
  rdlAllocSpec_frameX30 doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30 doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30

abbrev decimalAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom
abbrev cliFinishGrowAtom := rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliDoReserveAtom := rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom

/-! ## 1. Minimal-Context `do_reserve_and_handle` & Shared Framing Helpers -/

theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ]; omega
theorem bit63_false_of_lt_pow63 {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow h]

theorem ofNat64_ne_zero {n : Nat} (hpos : n ≠ 0) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro heq; have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht; exact hpos ht

theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len → Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem ptsToU64_pair_eq (addr v0 v1 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) =
      ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := by
  simpa [ptsToU64] using (ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by change 8 + 8 ≤ 2 ^ 64; decide)).symm

@[local simp] theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] theorem readSlice_8_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl
@[local simp] theorem word64_leBytes64 (b : BitVec 64) : word64OfBytesLE (leBytes64 b) 0 = b :=
  Carbon.Pure.word64OfBytesLE_leBytes64 b
@[local simp] theorem le128_w128_pair (a b : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) = leBytes64 a ++ leBytes64 b :=
  Carbon.Pure.leBytes128_word128OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 0)
    (by change 0 + 16 ≤ 16; decide)
@[local simp] theorem le128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := Carbon.Pure.leBytes128_append hi lo

theorem reaches_forget_sret24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p a b c : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗ ptsToU64 (p + 16#64) .full c) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) : Reaches onExit pc P post := by
  have h24 : (ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗ ptsToU64 (p + 16#64) .full c) =
      ptsTo p .full ((leBytes64 a ++ leBytes64 b) ++ leBytes64 c) := by
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := leBytes64 a ++ leBytes64 b) (bs2 := leBytes64 c) (by change 16 + 8 ≤ 2 ^ 64; decide)
    simpa [ptsToU64] using h.symm
  refine Reaches.bupd_left (Entails.trans hperm ?_) hk
  rw [h24]
  have hp := ptsTo_uninit_of_full p ((leBytes64 a ++ leBytes64 b) ++ leBytes64 c)
  change _ ⊢ |==> ptsToUninit p 24 at hp
  exact Entails.trans (sepConj_mono_left R hp) (bupd_frame_r _ R)

private abbrev stdFinishGrowAtom :=
  VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom
private abbrev stdDoReserveAtom :=
  VerifiedLibraries.RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom
private abbrev stdFgSym : String :=
  "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std"

private def twinPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      if id == stdFinishGrowAtom.id then pl.atomAddr cliFinishGrowAtom.id
      else if id == stdDoReserveAtom.id then pl.atomAddr cliDoReserveAtom.id
      else pl.atomAddr id
    symAddr := fun s => if s == stdFgSym then pl.atomAddr cliFinishGrowAtom.id else pl.symAddr s
    veneerAt := fun _ _ => none }

private theorem twinPl_sym {s : String} (pl : LinkPlacement)
    (h : (s == stdFgSym) = false := by decide) :
    (twinPl pl).symAddr s = pl.symAddr s := by dsimp [twinPl]; rw [h]; rfl

private def twinMallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : MallocngIface onExit (twinPl pl) :=
  { m with
    malloc_ok := by rw [twinPl_sym pl]; exact m.malloc_ok
    libc_malloc_impl_ok := by rw [twinPl_sym pl]; exact m.libc_malloc_impl_ok
    realloc_null_ok := by rw [twinPl_sym pl]; exact m.realloc_null_ok
    libc_realloc_null_ok := by rw [twinPl_sym pl]; exact m.libc_realloc_null_ok
    realloc_ok := by rw [twinPl_sym pl]; exact m.realloc_ok
    libc_realloc_ok := by rw [twinPl_sym pl]; exact m.libc_realloc_ok
    free_ok := by rw [twinPl_sym pl]; exact m.free_ok
    libc_free_ok := by rw [twinPl_sym pl]; exact m.libc_free_ok }
private def twinRelocOk (o1 o2 : Option RelocSite) : Bool :=
  match o1, o2 with
  | none, none => true
  | some r1, some r2 =>
    r1.kind == .call26 && r2.kind == .call26 && r1.addend == 0 && r2.addend == 0 &&
    (match r1.target, r2.target with
     | .sym s1 false, .sym s2 false => s1 == s2 && (s1 != stdFgSym)
     | .atom id1 0, .sym s2 false => id1 == cliFinishGrowAtom.id && s2 == stdFgSym
     | .atom id1 0, .atom id2 0 => id1 == cliFinishGrowAtom.id && id2 == stdFinishGrowAtom.id
     | _, _ => false)
  | _, _ => false
private def twinWordsOk (a1 a2 : CodeAtom) : Nat → Nat → Bool
  | 0, _ => true
  | 1, off => twinRelocOk (Carbon.ObjLink.relocSiteAt a1.relocs off) (Carbon.ObjLink.relocSiteAt a2.relocs off)
  | k + 2, off =>
    match Carbon.ObjLink.relaxableAdrpAddAt a1 off, Carbon.ObjLink.relaxableAdrpAddAt a2 off with
    | none, none =>
      match Carbon.ObjLink.relaxableGotPairAt a1 off, Carbon.ObjLink.relaxableGotPairAt a2 off with
      | none, none =>
        match Carbon.ObjLink.relaxableTlsIePairAt a1 off, Carbon.ObjLink.relaxableTlsIePairAt a2 off with
        | none, none =>
          twinRelocOk (Carbon.ObjLink.relocSiteAt a1.relocs off) (Carbon.ObjLink.relocSiteAt a2.relocs off) &&
          twinWordsOk a1 a2 (k + 1) (off + 4)
        | _, _ => false
      | _, _ => false
    | _, _ => false
termination_by structural n => n

private theorem twinTarget_eq (pl : LinkPlacement) (t1 t2 : Carbon.ObjLink.TargetRef) :
    (match t1, t2 with
     | .sym s1 false, .sym s2 false => s1 == s2 && (s1 != stdFgSym)
     | .atom id1 0, .sym s2 false => id1 == cliFinishGrowAtom.id && s2 == stdFgSym
     | .atom id1 0, .atom id2 0 => id1 == cliFinishGrowAtom.id && id2 == stdFinishGrowAtom.id
     | _, _ => false) = true →
    pl.resolveTarget t1 0 = (twinPl pl).resolveTarget t2 0 ∧
      pl.isUndefWeakTarget t1 = (twinPl pl).isUndefWeakTarget t2 := by
  cases t1 with
  | atom id1 a1 =>
    cases t2 with
    | atom id2 a2 =>
      rcases a1 with (_ | _) | _ <;> rcases a2 with (_ | _) | _ <;> try (intro h; cases h)
      simp only [Bool.and_eq_true, beq_iff_eq]; rintro ⟨rfl, rfl⟩
      dsimp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget, twinPl]
      exact ⟨rfl, rfl⟩
    | sym s2 w2 =>
      rcases a1 with (_ | _) | _ <;> cases w2 <;> try (intro h; cases h)
      simp only [Bool.and_eq_true, beq_iff_eq]; rintro ⟨rfl, rfl⟩
      dsimp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget, twinPl]
      exact ⟨by simp, rfl⟩
  | sym s1 w1 =>
    cases t2 with
    | atom _ _ => cases w1 <;> intro h <;> cases h
    | sym s2 w2 =>
      cases w1 <;> cases w2 <;> try (intro h; cases h)
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; rintro ⟨rfl, hne⟩
      refine ⟨?_, rfl⟩
      dsimp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, twinPl]
      rw [beq_eq_false_iff_ne.mpr hne]; rfl

private theorem twinWord_realizes_eq {id1 : Carbon.ObjLink.AtomId} (id2 : Carbon.ObjLink.AtomId)
    {pl : LinkPlacement} {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32}
    {o1 o2 : Option RelocSite} (hven : pl.veneerAt id1 off = none) :
    twinRelocOk o1 o2 = true →
    (match o1 with
     | none => wElf == w0
     | some r => Carbon.ObjLink.singleRelocRealizesWord id1 pl pc off w0 wElf r) =
    (match o2 with
     | none => wElf == w0
     | some r => Carbon.ObjLink.singleRelocRealizesWord id2 (twinPl pl) pc off w0 wElf r) := by
  cases o1 with
  | none => cases o2 with | none => intro _; rfl | some _ => intro h; cases h
  | some r1 =>
    cases o2 with
    | none => intro h; cases h
    | some r2 =>
      rcases r1 with ⟨off1, k1, t1, a1⟩; rcases r2 with ⟨off2, k2, t2, a2⟩
      simp only [twinRelocOk, Bool.and_eq_true, beq_iff_eq]
      rintro ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, htgt⟩
      have hres := twinTarget_eq pl t1 t2 htgt
      dsimp [Carbon.ObjLink.singleRelocRealizesWord]
      rw [hven, show (twinPl pl).veneerAt id2 off = none from rfl, hres.1, hres.2]

private theorem twinWords_realizes_eq (a1 a2 : CodeAtom) (pl : LinkPlacement)
    (hno_ven : ∀ off, pl.veneerAt a1.id off = none) (base : BitVec 64) :
    ∀ (n off : Nat) (r1 r2 : List (BitVec 8)),
      twinWordsOk a1 a2 n off = true →
      Carbon.ObjLink.codeAtomRealizesWords a1 pl base n off r1 r2 =
        Carbon.ObjLink.codeAtomRealizesWords a2 (twinPl pl) base n off r1 r2
  | 0, _, _, _, _ => rfl
  | 1, off, r1, r2, h => by
    dsimp only [twinWordsOk, Carbon.ObjLink.codeAtomRealizesWords] at h ⊢
    exact twinWord_realizes_eq (id1 := a1.id) a2.id (hno_ven off) h
  | k + 2, off, r1, r2, h => by
    dsimp only [twinWordsOk] at h
    cases ha1 : Carbon.ObjLink.relaxableAdrpAddAt a1 off <;>
      cases ha2 : Carbon.ObjLink.relaxableAdrpAddAt a2 off <;>
      rw [ha1, ha2] at h <;> try cases h
    cases hg1 : Carbon.ObjLink.relaxableGotPairAt a1 off <;>
      cases hg2 : Carbon.ObjLink.relaxableGotPairAt a2 off <;>
      rw [hg1, hg2] at h <;> try cases h
    cases ht1 : Carbon.ObjLink.relaxableTlsIePairAt a1 off <;>
      cases ht2 : Carbon.ObjLink.relaxableTlsIePairAt a2 off <;>
      rw [ht1, ht2] at h <;> try cases h
    simp only [Bool.and_eq_true] at h; rcases h with ⟨hw, hrest⟩
    conv => lhs; unfold Carbon.ObjLink.codeAtomRealizesWords; rw [ha1, hg1, ht1]
    conv => rhs; unfold Carbon.ObjLink.codeAtomRealizesWords; rw [ha2, hg2, ht2]
    have hw_eq := twinWord_realizes_eq (id1 := a1.id) a2.id (pc := base + BitVec.ofNat 64 off)
      (w0 := word32OfBytesLE r1 0) (wElf := word32OfBytesLE r2 0) (hno_ven off) hw
    have hr_eq := twinWords_realizes_eq a1 a2 pl hno_ven base (k + 1) (off + 4) (r1.drop 4) (r2.drop 4) hrest
    exact congrArg₂ Bool.and hw_eq hr_eq

private theorem codeAtomLoaded_twin (a1 a2 : CodeAtom) {pl : LinkPlacement}
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (haddr : pl.atomAddr a1.id = (twinPl pl).atomAddr a2.id)
    (hbytes : a1.bytes = a2.bytes) (halign : a1.align = a2.align)
    (hrel2 : a2.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) = true)
    (hwords : twinWordsOk a1 a2 (a1.bytes.length / 4) 0 = true) :
    CodeAtomLoaded a1 pl ⊢ CodeAtomLoaded a2 (twinPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun elfBytes => pure_sepConj_elim_left fun hreal1 => ?_
  refine Entails.trans ?_ (sepExists_intro _ elfBytes)
  rw [← haddr]; refine pure_sepConj_intro_left ?_ Entails.rfl
  unfold Carbon.ObjLink.codeAtomRealizesSlice at hreal1 ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hreal1 ⊢
  rcases hreal1 with ⟨⟨⟨⟨⟨hmod1, hlen1⟩, hal1⟩, hbnd1⟩, _hrel1⟩, hcw1⟩
  refine ⟨⟨⟨⟨⟨by rw [← hbytes]; exact hmod1, by rw [← hbytes]; exact hlen1⟩,
    by rw [← haddr, ← halign]; exact hal1⟩, by rw [← haddr, ← hbytes]; exact hbnd1⟩, hrel2⟩, ?_⟩
  rw [← haddr, ← hbytes, ← twinWords_realizes_eq a1 a2 pl (hno_ven a1.id) (pl.atomAddr a1.id)
    (a1.bytes.length / 4) 0 a1.bytes elfBytes hwords]
  exact hcw1

private theorem twinPl_addr_dr (pl : LinkPlacement) :
    (twinPl pl).atomAddr stdDoReserveAtom.id = pl.atomAddr cliDoReserveAtom.id := by
  have hne : (stdDoReserveAtom.id == stdFinishGrowAtom.id) = false := rfl
  dsimp [twinPl]; rw [hne]; rfl

set_option maxRecDepth 8192 in
private theorem dr_twin_loaded {pl : LinkPlacement} (hno_ven : ∀ id off, pl.veneerAt id off = none) :
    CodeAtomLoaded cliDoReserveAtom pl ⊢ CodeAtomLoaded stdDoReserveAtom (twinPl pl) :=
  codeAtomLoaded_twin cliDoReserveAtom stdDoReserveAtom hno_ven
    (twinPl_addr_dr pl).symm (beq_iff_eq.mp rfl) rfl rfl rfl

set_option maxRecDepth 8192 in
private theorem fg_twin_loaded {pl : LinkPlacement} (hno_ven : ∀ id off, pl.veneerAt id off = none) :
    CodeAtomLoaded cliFinishGrowAtom pl ⊢ CodeAtomLoaded stdFinishGrowAtom (twinPl pl) :=
  codeAtomLoaded_twin cliFinishGrowAtom stdFinishGrowAtom hno_ven
    rfl (beq_iff_eq.mp rfl) rfl rfl rfl

theorem cli_do_reserve_fresh_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail m.mallocStackNeed) := by
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_rt hrt
  rw [← twinPl_sym pl (s := rustNoAllocShimSym)] at hshim
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl_rt hrt hm
  rw [← twinPl_sym pl (s := rustAllocSym)] at halloc
  have hok := do_reserve_fresh_atom_ok (pl := twinPl pl) (twinMallocng m)
    selfPtr oldPtr elemAlign elemSize physAvail slotsAvail m.mallocStackNeed
    (Entails.trans hdr (dr_twin_loaded hno_ven)) (Entails.trans hfg (fg_twin_loaded hno_ven))
    rfl rfl rfl hshim halloc
  rw [twinPl_addr_dr pl] at hok; exact hok

theorem cli_do_reserve_grow_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  have hrealloc : ∀ oldReq : Nat,
      AbiCallOk onExit ((twinPl pl).symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail
          (Nat.max 64 m.reallocStackNeed)) := fun oldReq => by
    rw [twinPl_sym pl (s := rustReallocSym)]
    exact rust_realloc_in_runtime_ctx m oldPtr bs oldReq physAvail slotsAvail hpl_rt hrt hm
  have hok := do_reserve_grow_atom_ok (pl := twinPl pl) (twinMallocng m)
    selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail
    (Nat.max 64 m.reallocStackNeed)
    (Entails.trans hdr (dr_twin_loaded hno_ven)) (Entails.trans hfg (fg_twin_loaded hno_ven))
    rfl rfl hrealloc
  rw [twinPl_addr_dr pl] at hok; exact hok

/-! ## 2. `libsignal_cli::stores::decimal` (`decimalAtom`, `48i`) -/

private def decCap (n : Nat) : Nat := if n < 10 ^ 8 then 8 else 16
private def decPhys (n : Nat) : Nat :=
  if n < 10 ^ 8 then mallocPhysCost 8 else mallocPhysCost 8 + reallocPhysCost 16
private def decSlots (n : Nat) : Nat :=
  if n < 10 ^ 8 then mallocSlotsCost 8 else mallocSlotsCost 8 + reallocSlotsCost 16

private theorem decimalBytes_length_eq :
    ∀ (k n : Nat), 10 ^ k ≤ n → n < 10 ^ (k + 1) → (decimalBytes n).length = k + 1
  | 0, n, _, hlt => by rw [decimalBytes_le_nine (by omega)]; rfl
  | k + 1, n, hge, hlt => by
    have hgt9 : 9 < n := by have : 10 ≤ 10 ^ (k + 1) := Nat.le_self_pow (by omega) 10; omega
    rw [decimalBytes_gt_nine hgt9, List.length_append, List.length_singleton,
      decimalBytes_length_eq k (n / 10)
        (by rw [Nat.pow_succ] at hge; omega) (by rw [Nat.pow_succ] at hlt; omega)]

@[local simp] private theorem mov_w32_eq (id : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 id)) = BitVec.zeroExtend 64 id := by ext i hi; simp
@[local simp] private theorem zext_trunc_zext32 (id : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 id)) = BitVec.zeroExtend 64 id := by
  ext i hi; simp
@[local simp] private theorem movk_magic10 :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 ||| 3435921408#64)) =
    0xcccccccd#64 := rfl
@[local simp] private theorem ubfm_eq_true : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
@[local simp] private theorem umull_div10_bv (id : BitVec 32) :
    (BitVec.zeroExtend 64 id * 0xcccccccd#64) >>> 35 = BitVec.ofNat 64 (id.toNat / 10) := by
  have hn : id.toNat < 4294967296 := id.isLt
  have hz : (BitVec.zeroExtend 64 id).toNat = id.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega : id.toNat < 18446744073709551616)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, hz, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  change ((id.toNat * 3435973837) % 18446744073709551616) / 34359738368 =
    (id.toNat / 10) % 18446744073709551616
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
private theorem trunc8_zext64_32 (u : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 u) = BitVec.truncate 8 u := by ext i hi; simp
private theorem trunc8_trunc32 (u : BitVec 64) :
    BitVec.truncate 8 (BitVec.truncate 32 u) = BitVec.truncate 8 u := by ext i hi; simp
private theorem trunc8_orr64 (a b : BitVec 64) :
    BitVec.truncate 8 (a ||| b) = BitVec.truncate 8 a ||| BitVec.truncate 8 b := by ext i hi; simp
private theorem trunc8_sub32 (a b : BitVec 32) :
    BitVec.truncate 8 (a - b) = BitVec.truncate 8 a - BitVec.truncate 8 b := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_sub]; omega
private theorem trunc8_mul32 (a b : BitVec 32) :
    BitVec.truncate 8 (a * b) = BitVec.truncate 8 a * BitVec.truncate 8 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32),
    BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ← Nat.mul_mod]
private theorem trunc8_ofNat64 (n : Nat) :
    BitVec.truncate 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 64)]
private theorem trunc8_id32 (id : BitVec 32) :
    BitVec.truncate 8 id = BitVec.ofNat 8 id.toNat := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
private theorem rem10_byte (n : Nat) :
    (BitVec.ofNat 8 n - BitVec.ofNat 8 (n / 10) * 10#8) ||| 0x30#8 = 0x30#8 ||| BitVec.ofNat 8 (n % 10) := by
  rw [BitVec.or_comm]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (256 - ((n / 10) % 256 * (10#8).toNat) % 256 + n % 256) % 256 = (n % 10) % 256
  have : (10#8 : BitVec 8).toNat = 10 := rfl; rw [this]; omega

private theorem decimal_strb_byte (id : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (id - BitVec.truncate 32
        (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true then
          (BitVec.zeroExtend 64 id * BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 ||| 3435921408#64))) >>> 35
        else if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.SBFM) = true then
          (BitVec.zeroExtend 64 id * BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 ||| 3435921408#64))).sshiftRight 35
        else
          (BitVec.zeroExtend 64 id * BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 ||| 3435921408#64))) >>> 35 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1)) * BitVec.truncate 32 10#64) ||| 206158430256#64))) =
      0x30#8 ||| BitVec.ofNat 8 (id.toNat % 10) := by
  simp only [ubfm_eq_true, ↓reduceIte, movk_magic10, umull_div10_bv, trunc8_zext64_32, trunc8_trunc32,
    trunc8_orr64, trunc8_sub32, trunc8_mul32, trunc8_ofNat64]
  rw [trunc8_id32 id, show (206158430256#8 : BitVec 8) = 0x30#8 from rfl, rem10_byte]

private def decimalExactSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (k : Nat) (sretPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 80 * (k + 1) + 112 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1.truncate 32 = id ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      id.toNat < 10 ^ (k + 1) ∧ decPhys id.toNat ≤ physAvail ∧ decSlots id.toNat ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let n := id.toNat; let bs := decimalBytes n; let cap := decCap n
    ∃ₛ bufPtr : BitVec 64, ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block bufPtr cap ∗
      m.Heap (physAvail - decPhys n) (slotsAvail - decSlots n)

private theorem sp80_sret_bnd {sp : BitVec 64} (h80 : 80 ≤ sp.toNat) :
    ((sp - 80#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ ((sp - 80#64) + 8#64).toNat + 16 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 80#64).toNat = sp.toNat - 80 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 80 ≤ sp.toNat; exact h80)]; rfl
  have hadd : ((sp - 80#64) + 8#64).toNat = sp.toNat - 80 + 8 := by
    rw [BitVec.toNat_add, hsub]; change (sp.toNat - 80 + 8) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  omega

set_option maxHeartbeats 400000 in
private theorem decimal_base_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded decimalAtom pl)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx
      (decimalExactSpec m 0 sretPtr id physAvail slotsAvail) := by
  have v_dr := hno_ven decimalAtom.id 0xb8
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [decimalExactSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hsret24, hid10, hphys, hslots⟩ => ?_
  subst hx0
  have hn_lt10 : id.toNat < 10 := by simpa using hid10
  have hn_lt8 : id.toNat < 10 ^ 8 := by omega
  dsimp only [decCap, decPhys, decSlots] at hphys hslots ⊢
  simp only [hn_lt8, ↓reduceIte, decimalBytes_le_nine (by omega : id.toNat ≤ 9),
    List.length_singleton] at hphys hslots ⊢
  sym_stack_alloc 80
  have ⟨hs_bnd24, hs_bnd16⟩ := sp80_sret_bnd hsp_bound
  have hdr_call := cli_do_reserve_fresh_code_ok m ((rb.sp - 80#64) + 8#64) 1#64 1 1 physAvail slotsAvail
    hpl_rt hno_ven hdr hfg hrt hm
  stack_frame split (rb.sp - 80#64) [8, 24, 16, 8, 8, 16]
  rw [ptsToUninit_add (addr := (rb.sp - 80#64) + 8#64) (m := 16) (n := 8) (by decide)]
  sym_steps; rw [hx1]; simp only [mov_w32_eq]; sym_branch hbls
  · sym_steps
    have h1_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
    simp only [h1_64]
    rw [← ptsToU64_pair_eq ((rb.sp - 80#64) + 8#64) 0#64 1#64]
    simp only [BitVec.add_assoc]
    have hcap8 : rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat) = 8 := by decide
    have hpure_dr :
        (rb.sp - 80#64) + 8#64 = (rb.sp - 80#64) + 8#64 ∧ ((rb.sp - 80#64) + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
        (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
        1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat) ≤ MAX_MALLOC_REQ ∧
        mallocPhysCost (1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat)) ≤ physAvail ∧
        mallocSlotsCost (1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat)) ≤ slotsAvail := by
      rw [hcap8, Nat.one_mul]; exact ⟨rfl, hs_bnd16, rfl, rfl, by decide, by decide, by decide, by decide, hphys, hslots⟩
    sym_call hdr_call
    sym_open_inv as ⟨newPtr, hnp_ne, hnp_al, hnp_va, hnp_bnd⟩
    have hcap8_1 : rawVecGrowCapGen 1 0 1 = 8 := by decide
    simp only [hcap8_1, Nat.one_mul] at hnp_va hnp_bnd ⊢
    have hp_pair := ptsToU64_pair_eq ((rb.sp - 80#64) + 8#64) 8#64 newPtr
    simp only [BitVec.add_assoc] at hp_pair
    sep_rw [Entails.of_eq hp_pair]
    rw [ptsToUninit_add (addr := newPtr) (m := 1) (n := 7) (by decide)]
    rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8) (by decide)]
    sym_steps; rw [decimal_strb_byte id, Nat.mod_eq_of_lt hn_lt10]
    refine reaches_forget_sret24 ((rb.sp - 80#64) + 8#64) 8#64 newPtr 0#64
      (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl) ?_
    stack_frame join (rb.sp - 80#64); sym_stack_free
    simp only [le128_append64]; rw [← ptsToU64_pair_eq rb.x0 8#64 newPtr]
    sym_ret
    refine Entails.trans ?_ (bupd_intro _); sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    exact pure_sepConj_intro_left ⟨hnp_ne, by omega⟩ (by sep_cancel)
  · exfalso; simp only [BitVec.le_def] at hbls
    change decide (id.toNat ≤ 9) = false at hbls; rw [decide_eq_false_iff_not] at hbls; omega

set_option maxHeartbeats 400000 in
private theorem decimal_step_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (k : Nat) (hk_le : k + 1 ≤ 9)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded decimalAtom pl)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (ih0 : ∀ sretPtr id pa sa,
      AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (decimalExactSpec m 0 sretPtr id pa sa))
    (ih : ∀ sretPtr id pa sa,
      AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (decimalExactSpec m k sretPtr id pa sa))
    (sretPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx
      (decimalExactSpec m (k + 1) sretPtr id physAvail slotsAvail) := by
  by_cases hid9 : id.toNat ≤ 9
  · refine AbiCallOk.conseq (spec := decimalExactSpec m 0 sretPtr id physAvail slotsAvail)
      (by dsimp [decimalExactSpec]; omega)
      (fun rb => by
        dsimp only [decimalExactSpec]
        refine pure_sepConj_elim_left fun ⟨h1, h2, h3, _, h5, h6⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3, by omega, h5, h6⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) (ih0 sretPtr id physAvail slotsAvail)
  · have v_dr := hno_ven decimalAtom.id 0xb8
    apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [decimalExactSpec]
    refine reaches_pull_pure_4 fun ⟨hx0, hx1, hsret24, hid_pow, hphys, hslots⟩ => ?_
    subst hx0
    have hn_gt9 : 9 < id.toNat := by omega
    have hn_u32 : id.toNat < 2 ^ 32 := id.isLt
    have hq_lt : id.toNat / 10 < 10 ^ (k + 1) := by rw [Nat.pow_succ] at hid_pow; omega
    let qId : BitVec 32 := BitVec.ofNat 32 (id.toNat / 10)
    have hq_nat : qId.toNat = id.toNat / 10 := by dsimp [qId]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hphys_q : decPhys qId.toNat ≤ physAvail := by rw [hq_nat]; dsimp [decPhys] at hphys ⊢; split <;> split at hphys <;> omega
    have hslots_q : decSlots qId.toNat ≤ slotsAvail := by rw [hq_nat]; dsimp [decSlots] at hslots ⊢; split <;> split at hslots <;> omega
    sym_stack_alloc 80
    have ⟨hs_bnd24, hs_bnd16⟩ := sp80_sret_bnd hsp_bound
    stack_frame split (rb.sp - 80#64) [8, 24, 16, 8, 8, 16]
    sym_steps; rw [hx1]; simp only [mov_w32_eq]; sym_branch hbls
    · exfalso; simp only [BitVec.le_def, decide_eq_true_eq] at hbls; change id.toNat ≤ 9 at hbls; omega
    · sym_step; sym_step; sym_step; sym_step; sym_step
      conv in (if (Arm64.BitfieldOp.UBFM == _) = true then _ else _) => simp
      sym_step; simp only [BitVec.add_zero]
      refine reaches_inspect_regs fun rbCall hrbCall => ?_
      have hsp_call : rbCall.sp = rb.sp - 80#64 := by rw [hrbCall]
      have hsp_al_call : rbCall.sp.toNat % 16 = 0 := by
        rw [hsp_call, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
        change (rb.sp.toNat - 80) % 16 = 0; omega
      let remStack := 80 * (k + 1) + 112 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)
      let R_frame : SepProp :=
        ctx ∗ ptsToUninit (rb.sp - 80#64) 8 ∗ ptsTo ((rb.sp - 80#64) + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 80#64) + 48#64) .full (leBytes64 rb.x21) ∗ ptsToUninit ((rb.sp - 80#64) + 56#64) 8 ∗
        ptsTo ((rb.sp - 80#64) + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗ ptsToUninit rb.x0 24
      have hih := ((ih ((rb.sp - 80#64) + 8#64) qId physAvail slotsAvail).frame R_frame) rbCall remStack hsp_al_call (Nat.le_refl _)
      dsimp only [AbiSpec.frame, decimalExactSpec] at hih
      have hx0_c : rbCall.x0 = (rb.sp - 80#64) + 8#64 := by rw [hrbCall]
      have hx1_c : rbCall.x1.truncate 32 = qId := by
        rw [hrbCall]; dsimp only [qId]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
      have hpre_true :
          (⌜rbCall.x0 = (rb.sp - 80#64) + 8#64 ∧ rbCall.x1.truncate 32 = qId ∧ ((rb.sp - 80#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
            qId.toNat < 10 ^ (k + 1) ∧ decPhys qId.toNat ≤ physAvail ∧ decSlots qId.toNat ≤ slotsAvail⌝ : SepProp) = ⌜True⌝ :=
        congrArg Carbon.pure (propext ⟨fun _ => trivial, fun _ => ⟨hx0_c, hx1_c, hs_bnd24, by rw [hq_nat]; exact hq_lt, hphys_q, hslots_q⟩⟩)
      rw [hpre_true, hsp_call] at hih
      refine Reaches.mono_pre (by
        rw [show 80 * (k + 1 + 1) + 112 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed) - 80 = remStack by dsimp [remStack]; omega]
        dsimp only [R_frame]; sep_frame) (Reaches.bind_at hih ?_)
      have hx30_c : rbCall.x30 = pl.atomAddr decimalAtom.id + 60#64 := by rw [hrbCall]
      rw [hx30_c]
      sym_open_inv as ⟨rb1, bufPtr, hcs1, hbp_ne, hbp_bnd⟩
      rw [hq_nat] at hbp_bnd ⊢
      have hr1 : rb1 = { rb1 with
          sp := rb.sp - 80#64, x19 := rb.x0, x20 := BitVec.zeroExtend 64 id,
          x22 := rb.x22, x23 := rb.x23, x24 := rb.x24, x25 := rb.x25,
          x26 := rb.x26, x27 := rb.x27, x28 := rb.x28, x29 := (rb.sp - 80#64) + 32#64 } := by
        obtain ⟨h19, h20, h22, h23, h24, h25, h26, h27, h28, h29⟩ :
            rbCall.x19 = rb.x0 ∧ rbCall.x20 = BitVec.zeroExtend 64 id ∧ rbCall.x22 = rb.x22 ∧
            rbCall.x23 = rb.x23 ∧ rbCall.x24 = rb.x24 ∧ rbCall.x25 = rb.x25 ∧ rbCall.x26 = rb.x26 ∧
            rbCall.x27 = rb.x27 ∧ rbCall.x28 = rb.x28 ∧ rbCall.x29 = (rb.sp - 80#64) + 32#64 := by
          rw [hrbCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        cases rb1; cases hcs1; dsimp only at *; subst_vars; rfl
      rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hr1]
      dsimp only [R_frame]
      let bs0 := decimalBytes (id.toNat / 10)
      have hbs0_le10 : bs0.length ≤ 10 := decimalBytes_length_le_of_lt_pow10 9 _ (by omega)
      have hdig_eq : decimalBytes id.toNat = bs0 ++ [0x30#8 ||| BitVec.ofNat 8 (id.toNat % 10)] :=
        decimalBytes_gt_nine hn_gt9
      by_cases hgrow : 10 ^ 8 ≤ id.toNat ∧ id.toNat < 10 ^ 9
      · have hq_lt8 : id.toNat / 10 < 10 ^ 8 := by omega
        have hq_ge7 : 10 ^ 7 ≤ id.toNat / 10 := by omega
        have hbs0_len8 : (decimalBytes (id.toNat / 10)).length = 8 := decimalBytes_length_eq 7 _ hq_ge7 hq_lt8
        have hn_nlt8 : ¬(id.toNat < 10 ^ 8) := by omega
        dsimp only [bs0, decCap, decPhys, decSlots] at hbp_bnd hphys hslots hdig_eq ⊢
        simp only [hq_lt8, hn_nlt8, hbs0_len8, ↓reduceIte] at hbp_bnd hphys hslots ⊢
        sym_steps
        have h1_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
        simp only [h1_64, BitVec.add_assoc]
        have hdr_grow := cli_do_reserve_grow_code_ok m ((rb.sp - 80#64) + 8#64) bufPtr 1 1 8 bs0
          (physAvail - mallocPhysCost 8) (slotsAvail - mallocSlotsCost 8) hpl_rt hno_ven hdr hfg hrt hm
        have hcap16 : rawVecGrowCapGen 1 8 9 = 16 := by decide
        have hpure_dr :
            (rb.sp - 80#64) + 8#64 = (rb.sp - 80#64) + 8#64 ∧ ((rb.sp - 80#64) + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
            (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧
            1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ 1 ≤ 8 ∧ bufPtr ≠ 0#64 ∧ bs0.length ≤ 1 * 8 ∧
            1 * rawVecGrowCapGen 1 8 9 ≤ MAX_MALLOC_REQ ∧
            reallocPhysCost (1 * rawVecGrowCapGen 1 8 9) ≤ physAvail - mallocPhysCost 8 ∧
            reallocSlotsCost (1 * rawVecGrowCapGen 1 8 9) ≤ slotsAvail - mallocSlotsCost 8 := by
          dsimp only [bs0]; have h1_16 : 1 * 16 = 16 := rfl
          rw [hcap16, h1_16, hbs0_len8]
          exact ⟨rfl, hs_bnd16, rfl, rfl, by decide, by decide, by decide, by decide,
            hbp_ne, by decide, by decide, by omega, by omega⟩
        rw [show ptsToUninit (bufPtr + 8#64) (8 - 8) =
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs0.length) (8 - bs0.length) by dsimp [bs0]; rw [hbs0_len8]]
        dsimp only [bs0, remStack] at hdr_grow ⊢; sym_call hdr_grow
        sym_open_inv as ⟨newPtr, hnp_ne, hnp_al, hnp_va, hnp_bnd⟩
        simp only [hcap16, Nat.one_mul, hbs0_len8] at hnp_va hnp_bnd ⊢
        have hp_pair := ptsToU64_pair_eq ((rb.sp - 80#64) + 8#64) 16#64 newPtr
        simp only [BitVec.add_assoc] at hp_pair; sep_rw [Entails.of_eq hp_pair]
        rw [ptsToUninit_add (addr := newPtr + 8#64) (m := 1) (n := 7) (by decide)]
        rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8) (by decide)]
        sym_steps; rw [decimal_strb_byte id]
        refine reaches_forget_sret24 ((rb.sp - 80#64) + 8#64) 16#64 newPtr 8#64
          (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl) ?_
        stack_frame join (rb.sp - 80#64); sym_stack_free
        simp only [le128_append64]; rw [← ptsToU64_pair_eq rb.x0 16#64 newPtr]
        have hjoin_bs :
            (ptsTo newPtr .full (decimalBytes (id.toNat / 10)) ∗ ptsTo (newPtr + 8#64) .full [0x30#8 ||| BitVec.ofNat 8 (id.toNat % 10)]) =
              ptsTo newPtr .full (decimalBytes id.toNat) := by
          rw [hdig_eq, ptsTo_append (by simp [hbs0_len8]), hbs0_len8]
        sep_rw [Entails.of_eq hjoin_bs]
        have hlen9 : (decimalBytes id.toNat).length = 9 := by simp [hdig_eq, hbs0_len8]
        rw [hlen9]
        have hheap_ref :
            m.Heap (physAvail - mallocPhysCost 8 - reallocPhysCost 16 + freePhysRefund (1 * 8))
              (slotsAvail - mallocSlotsCost 8 - reallocSlotsCost 16) ⊢
            m.Heap (physAvail - (mallocPhysCost 8 + reallocPhysCost 16))
              (slotsAvail - (mallocSlotsCost 8 + reallocSlotsCost 16)) :=
          m.Heap_mono (by omega) (by omega)
        sep_rw [hheap_ref]
        have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hcs1
        rw [hrbCall] at hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd8', hd9', hd10', hd11', hd12', hd13', hd14', hd15'⟩ :=
          (‹Carbon.CalleeSavedPreserved _ _› : Carbon.CalleeSavedPreserved _ _)
        have _ := hd8'.trans hd8; have _ := hd9'.trans hd9; have _ := hd10'.trans hd10; have _ := hd11'.trans hd11
        have _ := hd12'.trans hd12; have _ := hd13'.trans hd13; have _ := hd14'.trans hd14; have _ := hd15'.trans hd15
        sym_ret
        refine Entails.trans ?_ (bupd_intro _); sep_cancel
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        exact pure_sepConj_intro_left ⟨hnp_ne, by omega⟩ (by sep_cancel)
      · have hcap_eq : decCap (id.toNat / 10) = decCap id.toNat ∧
            decPhys (id.toNat / 10) = decPhys id.toNat ∧
            decSlots (id.toNat / 10) = decSlots id.toNat ∧
            bs0.length + 1 ≤ decCap (id.toNat / 10) := by
          by_cases hlt8 : id.toNat < 10 ^ 8
          · have hq8 : id.toNat / 10 < 10 ^ 8 := by omega
            have hle7 : bs0.length ≤ 7 := decimalBytes_length_le_of_lt_pow10 6 _ (by omega)
            dsimp only [decCap, decPhys, decSlots]; simp only [hlt8, hq8, ↓reduceIte]
            exact ⟨trivial, trivial, trivial, by omega⟩
          · have hnq8 : ¬(id.toNat / 10 < 10 ^ 8) := by omega
            have hle9 : bs0.length ≤ 9 := decimalBytes_length_le_of_lt_pow10 8 _ (by omega)
            dsimp only [decCap, decPhys, decSlots]; simp only [hlt8, hnq8, ↓reduceIte]
            exact ⟨trivial, trivial, trivial, by omega⟩
        rcases hcap_eq with ⟨hc_eq, hp_eq, hs_eq, hbs0_lt_cap⟩
        rw [hc_eq] at hbp_bnd hbs0_lt_cap ⊢; rw [hp_eq, hs_eq]
        have hcap_8_16 : decCap id.toNat = 8 ∨ decCap id.toNat = 16 := by dsimp [decCap]; split <;> omega
        dsimp only [bs0] at hbs0_le10 hbs0_lt_cap hdig_eq ⊢
        generalize hce : decCap id.toNat = capN at hcap_8_16 hbp_bnd hbs0_lt_cap ⊢
        sym_steps; sym_branch hbeq
        · exfalso; simp only [beq_iff_eq] at hbeq
          have ht := congrArg BitVec.toNat hbeq; simp only [BitVec.toNat_ofNat] at ht
          rw [Nat.mod_eq_of_lt (by omega : capN < 18446744073709551616),
            Nat.mod_eq_of_lt (by omega : _ < 18446744073709551616)] at ht; omega
        · have hp_pair := ptsToU64_pair_eq ((rb.sp - 80#64) + 8#64) (BitVec.ofNat 64 capN) bufPtr
          simp only [BitVec.add_assoc] at hp_pair ⊢; sep_rw [Entails.of_eq hp_pair]
          rw [show capN - (decimalBytes (id.toNat / 10)).length =
              1 + (capN - ((decimalBytes (id.toNat / 10)).length + 1)) by omega,
            ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length)
              (m := 1) (by omega)]
          rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8) (by decide)]
          sym_steps; rw [decimal_strb_byte id]
          refine reaches_forget_sret24 ((rb.sp - 80#64) + 8#64) (BitVec.ofNat 64 capN) bufPtr
            (BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length)
            (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl) ?_
          dsimp only [remStack]; stack_frame join (rb.sp - 80#64); sym_stack_free
          simp only [le128_append64]; rw [← ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 capN) bufPtr]
          have hjoin_bs :
              (ptsTo bufPtr .full (decimalBytes (id.toNat / 10)) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length) .full
                  [0x30#8 ||| BitVec.ofNat 8 (id.toNat % 10)]) =
                ptsTo bufPtr .full (decimalBytes id.toNat) := by
            rw [hdig_eq, ptsTo_append (by simp; omega)]
          sep_rw [Entails.of_eq hjoin_bs]
          have hlen_succ : (decimalBytes id.toNat).length = (decimalBytes (id.toNat / 10)).length + 1 := by
            simp [hdig_eq]
          have hbv_succ : BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length + 1#64 =
              BitVec.ofNat 64 (decimalBytes id.toNat).length := by
            rw [hlen_succ]; bv_omega
          rw [hbv_succ, hlen_succ]
          have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hcs1
          rw [hrbCall] at hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
          sym_ret; refine Entails.trans ?_ (bupd_intro _); sep_cancel
          refine Entails.trans ?_ (sepExists_intro _ bufPtr)
          exact pure_sepConj_intro_left ⟨hbp_ne, by omega⟩ (by sep_cancel)

private theorem decimal_bounded_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (k : Nat) (hk_le : k ≤ 9)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded decimalAtom pl) (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    ∀ sretPtr id pa sa, AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (decimalExactSpec m k sretPtr id pa sa) := by
  induction k with
  | zero => intro s i p a; exact decimal_base_ok m s i p a hpl_rt hno_ven hcode hdr hfg hrt hm
  | succ j ih =>
    intro s i p a; exact decimal_step_ok m j hk_le hpl_rt hno_ven hcode hdr hfg hrt hm
      (fun s i p a => decimal_base_ok m s i p a hpl_rt hno_ven hcode hdr hfg hrt hm) (ih (by omega)) s i p a

theorem stores_decimal_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32)
    (physAvail slotsAvail : Nat) (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded decimalAtom pl) (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (decimalSpec m sretPtr id physAvail slotsAvail) := by
  by_cases hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64
  · have hp_le : decPhys id.toNat ≤ DECIMAL_PHYS := by
      dsimp [decPhys, DECIMAL_PHYS]
      have : mallocPhysCost 8 + reallocPhysCost 16 ≤ IO_STEP_PHYS := by
        dsimp [mallocPhysCost, reallocPhysCost, IO_STEP_PHYS]; decide
      split <;> omega
    have hs_le : decSlots id.toNat ≤ DECIMAL_SLOTS := by
      dsimp [decSlots, DECIMAL_SLOTS]
      have := mallocSlotsCost_le_io_step 8; have := reallocSlotsCost_le_io_step 16; split <;> omega
    refine AbiCallOk.conseq (spec := decimalExactSpec m 9 sretPtr id physAvail slotsAvail)
      (by dsimp [decimalExactSpec, decimalSpec]; omega)
      (fun rb => by
        dsimp only [decimalSpec, decimalExactSpec]
        refine pure_sepConj_elim_left fun ⟨h1, h2, h3, hp, hs⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3, by have := id.isLt; omega, by omega, by omega⟩ Entails.rfl)
      (fun _ _ => ?_)
      (decimal_bounded_ok m 9 (by decide) hpl_rt hno_ven hcode hdr hfg hrt hm sretPtr id physAvail slotsAvail)
    dsimp only [decimalExactSpec, decimalSpec, RustVecU8Own]
    refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hbp_ne, hbp_bnd⟩ => ?_
    have hlen_le : (decimalBytes id.toNat).length ≤ decCap id.toNat := by
      by_cases h8 : id.toNat < 10 ^ 8
      · have := decimalBytes_length_le_of_lt_pow10 7 id.toNat h8; dsimp only [decCap]; simp only [h8, ↓reduceIte]; omega
      · have := decimalBytes_length_le_of_lt_pow10 9 id.toNat (by have := id.isLt; omega)
        dsimp only [decCap]; simp only [h8, ↓reduceIte]; omega
    have hc_pos : decCap id.toNat ≠ 0 := by dsimp [decCap]; split <;> decide
    have hc_63 : decCap id.toNat < 2 ^ 63 := by dsimp [decCap]; split <;> decide
    have hhm : m.Heap (physAvail - decPhys id.toNat) (slotsAvail - decSlots id.toNat) ⊢
        m.Heap (physAvail - DECIMAL_PHYS) (slotsAvail - DECIMAL_SLOTS) :=
      m.Heap_mono (by omega) (by omega)
    sep_rw [hhm]; sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ (decCap id.toNat))
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    simp only [hc_pos, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨hsret24, hlen_le, hc_63, hbp_ne, hbp_bnd⟩ (by sep_cancel)
  · apply AbiCallOk.of_exact_stack; intro rb _hsp
    dsimp only [decimalSpec]; exact reaches_pull_pure_4 fun ⟨_, _, hs, _, _⟩ => (hsret24 hs).elim

theorem stores_decimal_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (decimalSpec m sretPtr id physAvail slotsAvail) :=
  stores_decimal_code_ok m sretPtr id physAvail slotsAvail hpl.runtime hpl.no_veneers
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hrt hm

theorem stores_decimal_stores_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx (decimalSpec m sretPtr id physAvail slotsAvail) := by
  have hc1 : ctx ⊢ CliStoresCodeCtxPart1 pl := Entails.trans hctx (by unfold CliStoresLoadedCtx; sep_cancel)
  exact stores_decimal_code_ok m sretPtr id physAvail slotsAvail hpl.runtime hpl.no_veneers
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel)) hrt hm

end LibsignalBinary.Proofs.Cli.ParseFmt2
