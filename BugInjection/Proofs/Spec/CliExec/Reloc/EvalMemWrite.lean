/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemRead
public import BugInjection.Proofs.Spec.CliExec.FastEvalCryptoSimd
import BugInjection.Proofs.Spec.CliExec.SyscallFsSound

set_option autoImplicit false

/-!
# Relocation-Aware Memory Evaluator: Uniform Byte & Block Writes

Proves preservation of `EnvValid`, `CanonMemValid`, `RelocMemAgrees`, `RelocAgrees`,
and `Memory.KeepsFrozen` under single-byte, multi-byte (`writeSized`), SIMD
(`writeSimdSized`), cache-line zeroing (`writeZero64`), and multi-register SIMD
load/store operations over `AddrLoc`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemWrite

open Arm64
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.FastEval (fastSimdStoreRegs)
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound
  (keepsFrozen_refl keepsFrozen_trans keepsFrozen_write8_of_w perm_write8_eq)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemRead

public section

/-! ## Uniform Single-Byte & Multi-Byte Write Preservation -/

theorem write8_mem_preserves {rm : RelocMeta} {fm : FastMem} {env : Nat → BitVec 64} {m : Memory}
    (hrv : RegionsCanonValid rm.regions rm.nextCanonBase)
    (henv : EnvValid rm.regions fm env) (hcv : CanonMemValid rm.regions fm)
    (hma : RelocMemAgrees rm fm env m) {loc : AddrLoc} (hval : loc.Valid rm.regions 1)
    (hcw : fm.canWrite loc.canonAddr 1 = true)
    {bc br : BitVec 8} {bt : ByteTag} (hbt : ByteTag.Agrees env bc br bt) :
    let fm' := fm.write8 loc.canonAddr bc
    let m' := m.write8 (loc.realAddr env) br
    let mt' := setMemByteTag rm.memTags loc.canonAddr bt
    EnvValid rm.regions fm' env ∧ CanonMemValid rm.regions fm' ∧
    RelocMemAgrees { rm with memTags := mt' } fm' env m' ∧
    m.KeepsFrozen m' ∧ (∀ a, fm'.perm a = fm.perm a) ∧ (∀ a, m'.perm a = m.perm a) := by
  let cm : Memory := ⟨fm.cellAt⟩; have hcm : fm.Agrees cm := fun _ => rfl
  have hcw_m := canWrite_real_of_canon henv hma hval hcw
  have hw_m : (m.perm (loc.realAddr env)).w = true := by
    simp only [Mem.canWrite, Mem.allPerm, Bool.and_true] at hcw_m
    exact (Bool.and_eq_true _ _ |>.mp hcw_m).1
  have hfm_ag : (fm.write8 loc.canonAddr bc).Agrees (cm.write8 loc.canonAddr bc) :=
    FastMem.write8_agrees hcm loc.canonAddr bc
  have hfm_perm : ∀ a, (fm.write8 loc.canonAddr bc).perm a = fm.perm a := fun a => by
    rw [FastMem.perm_eq hfm_ag a, FastMem.perm_eq hcm a]; exact perm_write8_eq cm loc.canonAddr bc a
  have hmap_c : fm.cellAt loc.canonAddr ≠ none := fun hnone => by
    have hcw_cm := hcw; rw [FastMem.canWrite_eq hcm] at hcw_cm
    simp only [Mem.canWrite, Mem.allPerm, Mem.perm, cm, hnone] at hcw_cm; cases hcw_cm
  have hca_at : CellAgrees env (fm.cellAt loc.canonAddr) (m.cells (loc.realAddr env))
      (getMemByteTag rm.memTags loc.canonAddr) := by
    simpa using cellAgrees_at_loc_of_mapped henv hma hval (k := 0) (by decide) (by simpa using hmap_c)
  have hca_new : CellAgrees env ((fm.write8 loc.canonAddr bc).cellAt loc.canonAddr)
      ((m.write8 (loc.realAddr env) br).cells (loc.realAddr env)) bt := by
    rw [hfm_ag loc.canonAddr, Mem.write8, Mem.write8]; simp only [↓reduceIte, cm]
    cases h1 : fm.cellAt loc.canonAddr with
    | none => exact absurd h1 hmap_c
    | some c1 =>
      cases h2 : m.cells (loc.realAddr env) with
      | none => rw [h1, h2] at hca_at; exact False.elim hca_at
      | some c2 =>
        rw [h1, h2] at hca_at
        rcases c1 with ⟨p1, _⟩; rcases c2 with ⟨p2, _⟩
        dsimp only [CellAgrees] at hca_at ⊢
        rcases hca_at with ⟨hp, _⟩; subst hp
        cases p1 with
        | none => exact ⟨rfl, hbt⟩
        | some pv => exact ⟨rfl, hbt⟩
  have hne_fm : ∀ a, a ≠ loc.canonAddr → (fm.write8 loc.canonAddr bc).cellAt a = fm.cellAt a := by
    intro a hne; rw [hfm_ag a, Mem.write8]; simp [hne, cm]
  have hne_m : ∀ a, a ≠ loc.realAddr env → (m.write8 (loc.realAddr env) br).cells a = m.cells a := by
    intro a hne; rw [Mem.write8]; simp [hne]
  have hbase : BASE_VA_LIMIT = 2 ^ 47 := rfl; have hul : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl
  cases loc with
  | base ea =>
    dsimp only [AddrLoc.canonAddr, AddrLoc.realAddr] at *
    have hea_lt : ea.toNat < BASE_VA_LIMIT := by have : ea.toNat + 1 ≤ BASE_VA_LIMIT := hval; omega
    have hreg_ne : ∀ (r : Nat) (hr : r < rm.regions.length) off, off < rm.regions[r].size →
        rm.regions[r].canonBase + BitVec.ofNat 64 off ≠ ea := fun r hr off hoff heq => by
      have hent := hrv.entries r hr; have hnat := congrArg BitVec.toNat heq
      rw [bv64_add_ofNat_toNat (by omega)] at hnat; omega
    have hreal_ne : ∀ (r : Nat) (hr : r < rm.regions.length), rm.regions[r].live = true →
        ∀ off < rm.regions[r].size, env r + BitVec.ofNat 64 off ≠ ea := fun r hr hl off hoff heq => by
      have hnone := henv.disjoint_base r hr hl off hoff (heq ▸ hea_lt)
      rw [heq] at hnone; exact hmap_c hnone
    refine ⟨?_, ?_, ?_, keepsFrozen_write8_of_w hw_m br, hfm_perm, perm_write8_eq m ea br⟩
    · exact {
        bounds := henv.bounds,
        live_disjoint := henv.live_disjoint,
        disjoint_base := fun r hr hl o ho hlt => by
          rw [hne_fm _ (hreal_ne r hr hl o ho)]; exact henv.disjoint_base r hr hl o ho hlt }
    · exact {
        live_mapped_rw := fun r hr hl o ho => by
          rw [hne_fm _ (hreg_ne r hr o ho)]; exact hcv.live_mapped_rw r hr hl o ho,
        upper_only_live := fun a hge hne => by
          rw [hne_fm a (fun h => by subst h; omega)] at hne; exact hcv.upper_only_live a hge hne }
    · exact {
        live_region := fun r hr hl o ho => by
          have hcne := hreg_ne r hr o ho; have hrne := hreal_ne r hr hl o ho
          rw [hne_fm _ hcne, hne_m _ hrne, getMemByteTag_setMemByteTag_ne _ hcne.symm]
          exact hma.live_region r hr hl o ho,
        non_region_base := fun a hn hl => by
          by_cases ha : a = ea
          · subst ha; rw [getMemByteTag_setMemByteTag_same]; exact hca_new
          · rw [hne_fm a ha, hne_m a ha, getMemByteTag_setMemByteTag_ne _ (Ne.symm ha)]
            exact hma.non_region_base a hn hl,
        non_region_upper := fun a hn hge => by
          rw [hne_m a (fun h => by subst h; omega)]; exact hma.non_region_upper a hn hge }
  | region r canonEa off =>
    dsimp only [AddrLoc.canonAddr, AddrLoc.realAddr] at *
    obtain ⟨hr, hlive, hca, hsz⟩ := hval
    have hent := hrv.entries r hr; have hbnd := henv.bounds r hr
    have hca_nat : canonEa.toNat = rm.regions[r].canonBase.toNat + off := by
      rw [hca]; exact bv64_add_ofNat_toNat (by omega)
    have hre_nat : (env r + BitVec.ofNat 64 off).toNat = (env r).toNat + off :=
      bv64_add_ofNat_toNat (by omega)
    have hin_real : InRealRegion rm.regions env (env r + BitVec.ofNat 64 off) r hr :=
      ⟨hlive, by omega, by omega⟩
    refine ⟨?_, ?_, ?_, keepsFrozen_write8_of_w hw_m br, hfm_perm, perm_write8_eq m _ br⟩
    · exact {
        bounds := henv.bounds,
        live_disjoint := henv.live_disjoint,
        disjoint_base := fun r' hr' hl' o' ho' hlt => by
          rw [hne_fm _ (fun h => by have := congrArg BitVec.toNat h; omega)]
          exact henv.disjoint_base r' hr' hl' o' ho' hlt }
    · exact {
        live_mapped_rw := fun r' hr' hl' o' ho' => by
          by_cases heq : rm.regions[r'].canonBase + BitVec.ofNat 64 o' = canonEa
          · rw [heq, hfm_ag canonEa, Mem.write8]
            obtain ⟨vm, _, hcell⟩ := hcv.live_mapped_rw r' hr' hl' o' ho'; rw [heq] at hcell
            exact ⟨Arm64.VmMeta.onWrite vm, bc, by simp [cm, hcell]⟩
          · rw [hne_fm _ heq]; exact hcv.live_mapped_rw r' hr' hl' o' ho',
        upper_only_live := fun a hge hne => by
          by_cases ha : a = canonEa
          · subst ha; exact ⟨r, hr, hlive, by omega, by omega⟩
          · rw [hne_fm a ha] at hne; exact hcv.upper_only_live a hge hne }
    · exact {
        live_region := fun r' hr' hl' o' ho' => by
          dsimp only at hr' hl' ho' ⊢
          by_cases hre : r' = r
          · subst hre; by_cases hoe : o' = off
            · subst hoe; rw [← hca, getMemByteTag_setMemByteTag_same]; exact hca_new
            · have hcne : rm.regions[r'].canonBase + BitVec.ofNat 64 o' ≠ canonEa := fun h => by
                have := congrArg BitVec.toNat h; rw [bv64_add_ofNat_toNat (by omega), hca_nat] at this; omega
              have hrne : env r' + BitVec.ofNat 64 o' ≠ env r' + BitVec.ofNat 64 off := fun h => by
                have := congrArg BitVec.toNat h; rw [bv64_add_ofNat_toNat (by omega), hre_nat] at this; omega
              rw [hne_fm _ hcne, hne_m _ hrne, getMemByteTag_setMemByteTag_ne _ hcne.symm]
              exact hma.live_region r' hr' hl' o' ho'
          · have hent' := hrv.entries r' hr'; have hbnd' := henv.bounds r' hr'
            have hdc := hrv.disjoint r' r hr' hr hre; have hdr := henv.live_disjoint r' r hr' hr hre hl' hlive
            have hcne : rm.regions[r'].canonBase + BitVec.ofNat 64 o' ≠ canonEa := fun h => by
              have := congrArg BitVec.toNat h; rw [bv64_add_ofNat_toNat (by omega), hca_nat] at this; omega
            have hrne : env r' + BitVec.ofNat 64 o' ≠ env r + BitVec.ofNat 64 off := fun h => by
              have := congrArg BitVec.toNat h; rw [bv64_add_ofNat_toNat (by omega), hre_nat] at this; omega
            rw [hne_fm _ hcne, hne_m _ hrne, getMemByteTag_setMemByteTag_ne _ hcne.symm]
            exact hma.live_region r' hr' hl' o' ho',
        non_region_base := fun a hn hl => by
          have hcne : a ≠ canonEa := fun h => by subst h; omega
          have hrne : a ≠ env r + BitVec.ofNat 64 off := fun h => hn r hr (h ▸ hin_real)
          rw [hne_fm a hcne, hne_m a hrne, getMemByteTag_setMemByteTag_ne _ hcne.symm]
          exact hma.non_region_base a hn hl,
        non_region_upper := fun a hn hge => by
          have hrne : a ≠ env r + BitVec.ofNat 64 off := fun h => hn r hr (h ▸ hin_real)
          rw [hne_m a hrne]; exact hma.non_region_upper a hn hge }

private theorem memInv_congr_cellAt {rm : RelocMeta} {fm1 fm2 : FastMem} {env : Nat → BitVec 64}
    {m : Memory} (hcell : ∀ a, fm2.cellAt a = fm1.cellAt a)
    (henv : EnvValid rm.regions fm1 env) (hcv : CanonMemValid rm.regions fm1)
    (hma : RelocMemAgrees rm fm1 env m) :
    EnvValid rm.regions fm2 env ∧ CanonMemValid rm.regions fm2 ∧ RelocMemAgrees rm fm2 env m :=
  ⟨{ henv with disjoint_base := fun r hr hl o ho hlt => by rw [hcell]; exact henv.disjoint_base r hr hl o ho hlt },
   { live_mapped_rw := fun r hr hl o ho => by rw [hcell]; exact hcv.live_mapped_rw r hr hl o ho,
     upper_only_live := fun a hge hne => by rw [hcell] at hne; exact hcv.upper_only_live a hge hne },
   { live_region := fun r hr hl o ho => by rw [hcell]; exact hma.live_region r hr hl o ho,
     non_region_base := fun a hn hl => by rw [hcell]; exact hma.non_region_base a hn hl,
     non_region_upper := hma.non_region_upper }⟩

private theorem relocSetMem_of_memInv {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {fm' : FastMem} {m' : Memory} {mt' : MemTags}
    (henv : EnvValid st.rm.regions fm' env) (hcv : CanonMemValid st.rm.regions fm')
    (hma : RelocMemAgrees { st.rm with memTags := mt' } fm' env m') :
    RelocAgrees { fs := st.fs.setMem fm', rm := { st.rm with memTags := mt' } } env (s.setMem m') := by
  rcases st with ⟨⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩, rm⟩
  rcases fm' with ⟨l', sb', top'⟩
  exact { hag with envValid := henv, canonValid := hcv, memAgrees := hma }

private def setMemByteTagsList (mt : MemTags) (ea : BitVec 64) : List ByteTag → MemTags
  | [] => mt
  | t :: ts => setMemByteTagsList (setMemByteTag mt ea t) (ea + 1#64) ts

private theorem clearMemTagsLoop_eq_setList (mt : MemTags) (ea : BitVec 64) (n : Nat) :
    clearMemTagsLoop mt ea n = setMemByteTagsList mt ea (List.replicate n .concrete) := by
  induction n generalizing mt ea with
  | zero => rfl
  | succ n ih => exact ih _ _

private theorem writeBytes_mem_preserves {env : Nat → BitVec 64}
    (bs : List (BitVec 8 × BitVec 8 × ByteTag)) :
    ∀ {rm : RelocMeta} {fm : FastMem} {m : Memory} {loc : AddrLoc},
      RegionsCanonValid rm.regions rm.nextCanonBase →
      EnvValid rm.regions fm env → CanonMemValid rm.regions fm →
      RelocMemAgrees rm fm env m → loc.Valid rm.regions bs.length →
      fm.canWrite loc.canonAddr bs.length = true →
      (∀ p ∈ bs, ByteTag.Agrees env p.1 p.2.1 p.2.2) →
      let fm' := fm.writeBytesSlow loc.canonAddr (bs.map Prod.fst)
      let m' := m.writeBytes (loc.realAddr env) (bs.map fun p => p.2.1)
      let mt' := setMemByteTagsList rm.memTags loc.canonAddr (bs.map fun p => p.2.2)
      EnvValid rm.regions fm' env ∧ CanonMemValid rm.regions fm' ∧
      RelocMemAgrees { rm with memTags := mt' } fm' env m' ∧
      m.KeepsFrozen m' ∧ (∀ a, fm'.perm a = fm.perm a) := by
  induction bs with
  | nil => intro rm fm m loc _ he hc hm _ _ _; exact ⟨he, hc, hm, keepsFrozen_refl m, fun _ => rfl⟩
  | cons p rest ih =>
    intro rm fm m loc hrv henv hcv hma hval hcw hbt
    have hcw0 : fm.canWrite loc.canonAddr 1 = true := by
      simpa using canWrite_subrange hcw (k := 0) (m := 1) (by simp)
    have h1 := write8_mem_preserves hrv henv hcv hma (hval.mono (by simp)) hcw0 (hbt p (by simp))
    have hval_r : (loc.shift 1).Valid rm.regions rest.length :=
      (by simpa [Nat.add_comm] using hval : loc.Valid rm.regions (1 + rest.length)).shift_valid
    have hcw_r : (fm.write8 loc.canonAddr p.1).canWrite (loc.shift 1).canonAddr rest.length = true := by
      rw [canWrite_step_of_perm h1.2.2.2.2.1, AddrLoc.canonAddr_shift]
      exact canWrite_subrange hcw (k := 1) (m := rest.length) (by simp [Nat.add_comm])
    have h2 := ih (rm := { rm with memTags := setMemByteTag rm.memTags loc.canonAddr p.2.2 })
      hrv h1.1 h1.2.1 h1.2.2.1 hval_r hcw_r (fun q hq => hbt q (by simp [hq]))
    rw [AddrLoc.canonAddr_shift, AddrLoc.realAddr_shift] at h2
    exact ⟨h2.1, h2.2.1, h2.2.2.1, keepsFrozen_trans h1.2.2.2.1 h2.2.2.2.1,
      fun a => (h2.2.2.2.2 a).trans (h1.2.2.2.2.1 a)⟩

private theorem extractLsb'_eq_bv64Byte (w : Nat) (_hw : w ≤ 64) (v : BitVec 64) (j : Nat)
    (hj : 8 * j + 8 ≤ w) : (v.truncate w).extractLsb' (8 * j) 8 = bv64Byte v j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [bv64Byte, BitVec.truncate, hi, show 8 * j + i < w by omega]

private def widthIndices : MemWidth → List Nat
  | .B8 => [0]
  | .H16 => [0, 1]
  | .W32 => [0, 1, 2, 3]
  | .X64 => [0, 1, 2, 3, 4, 5, 6, 7]

private theorem writeMemRegTag_eq_setList (mt : MemTags) (ea : BitVec 64) (sz : MemWidth) (rt : RegTag) :
    writeMemRegTag mt ea sz.bytes rt =
      setMemByteTagsList mt ea ((widthIndices sz).map rt.getByte) := by
  have ha : ∀ k : Nat, ea + BitVec.ofNat 64 k + 1#64 = ea + BitVec.ofNat 64 (k + 1) := fun k => by
    rw [bv64_add_ofNat_add]
  have ha2 : ea + 1#64 + 1#64 = ea + 2#64 := ha 1
  have ha3 : ea + 2#64 + 1#64 = ea + 3#64 := ha 2
  have ha4 : ea + 3#64 + 1#64 = ea + 4#64 := ha 3
  have ha5 : ea + 4#64 + 1#64 = ea + 5#64 := ha 4
  have ha6 : ea + 5#64 + 1#64 = ea + 6#64 := ha 5
  have ha7 : ea + 6#64 + 1#64 = ea + 7#64 := ha 6
  cases rt with
  | concrete =>
    rw [writeMemRegTag_concrete_eq, clearMemTagsLoop_eq_setList]
    apply congrArg (setMemByteTagsList mt ea); cases sz <;> rfl
  | ptr r o =>
    cases sz <;> dsimp only [writeMemRegTag, MemWidth.bytes, widthIndices, List.map, setMemByteTagsList]
    · rfl
    · rfl
    · rw [ha2, ha3]; rfl
    · rw [ha2, ha3, ha4, ha5, ha6, ha7]; rfl
  | bytes b0 b1 b2 b3 b4 b5 b6 b7 =>
    cases sz <;> dsimp only [writeMemRegTag, MemWidth.bytes, widthIndices, List.map, setMemByteTagsList]
    · rfl
    · rfl
    · rw [ha2, ha3]; rfl
    · rw [ha2, ha3, ha4, ha5, ha6, ha7]; rfl

theorem writeSized_agrees_of_loc {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {loc : AddrLoc} (sz : MemWidth)
    (hval : loc.Valid st.rm.regions sz.bytes)
    (hcw : st.fs.mem.canWrite loc.canonAddr sz.bytes = true)
    {vc vr : BitVec 64} {rt : RegTag} (hrt : RegTag.Agrees env vc vr rt) :
    let fm' := st.fs.mem.writeSized sz loc.canonAddr vc
    let m' := s.mem.writeSized sz (loc.realAddr env) vr
    let mt' := writeMemRegTag st.rm.memTags loc.canonAddr sz.bytes rt
    RelocAgrees { fs := st.fs.setMem fm', rm := { st.rm with memTags := mt' } } env (s.setMem m') ∧
    s.mem.KeepsFrozen m' ∧ (∀ a, fm'.perm a = st.fs.mem.perm a) := by
  let cm : Memory := ⟨st.fs.mem.cellAt⟩; have hcm : st.fs.mem.Agrees cm := fun _ => rfl
  let mk (j : Nat) := (bv64Byte vc j, bv64Byte vr j, rt.getByte j)
  have hmk : ∀ j < 8, ByteTag.Agrees env (mk j).1 (mk j).2.1 (mk j).2.2 := fun j hj => hrt j hj
  have hfinish : ∀ (bs : List (BitVec 8 × BitVec 8 × ByteTag)) (hlen : bs.length = sz.bytes),
      (∀ p ∈ bs, ByteTag.Agrees env p.1 p.2.1 p.2.2) →
      (∀ a, (st.fs.mem.writeSized sz loc.canonAddr vc).cellAt a =
        (st.fs.mem.writeBytesSlow loc.canonAddr (bs.map Prod.fst)).cellAt a) →
      s.mem.writeSized sz (loc.realAddr env) vr = s.mem.writeBytes (loc.realAddr env) (bs.map fun p => p.2.1) →
      bs.map (fun p => p.2.2) = (widthIndices sz).map rt.getByte →
      RelocAgrees { fs := st.fs.setMem (st.fs.mem.writeSized sz loc.canonAddr vc),
                    rm := { st.rm with memTags := writeMemRegTag st.rm.memTags loc.canonAddr sz.bytes rt } }
        env (s.setMem (s.mem.writeSized sz (loc.realAddr env) vr)) ∧
      s.mem.KeepsFrozen (s.mem.writeSized sz (loc.realAddr env) vr) ∧
      (∀ a, (st.fs.mem.writeSized sz loc.canonAddr vc).perm a = st.fs.mem.perm a) := by
    intro bs hlen hbt hcell hm htags
    have hw := writeBytes_mem_preserves bs hag.regionsValid hag.envValid hag.canonValid hag.memAgrees
      (hlen ▸ hval) (hlen ▸ hcw) hbt
    have ⟨he, hc, hma⟩ := memInv_congr_cellAt
      (rm := { st.rm with memTags := setMemByteTagsList st.rm.memTags loc.canonAddr (bs.map fun p => p.2.2) })
      hcell hw.1 hw.2.1 hw.2.2.1
    rw [hm, writeMemRegTag_eq_setList, ← htags]
    exact ⟨relocSetMem_of_memInv hag he hc hma, hw.2.2.2.1,
      fun a => by rw [← hw.2.2.2.2 a]; simp only [FastMem.perm, hcell]⟩
  have hex64 : ∀ (v : BitVec 64) j, j < 8 → v.extractLsb' (8 * j) 8 = bv64Byte v j := fun v j hj => by
    simpa using extractLsb'_eq_bv64Byte 64 (by decide) v j (by omega)
  cases sz with
  | B8 =>
    refine hfinish [mk 0] rfl (by simp [hmk 0 (by decide)]) (fun a => ?_) ?_ rfl
    · rw [FastMem.writeSized, FastMem.write8_agrees hcm, FastMem.writeBytesSlow_agrees hcm]
      simp [Mem.writeBytes, bv64Byte, mk]
    · simp [Mem.writeSized, Mem.writeBytes, bv64Byte, mk]
  | H16 =>
    refine hfinish [mk 0, mk 1] rfl (by simp [hmk 0 (by decide), hmk 1 (by decide)]) (fun a => ?_) ?_ rfl
    · rw [FastMem.writeSized, FastMem.write16_agrees hcm, FastMem.writeBytesSlow_agrees hcm, Mem.write16]
      simp [Mem.writeBytes, extractLsb'_eq_bv64Byte 16 (by decide) vc 0 (by decide),
        extractLsb'_eq_bv64Byte 16 (by decide) vc 1 (by decide), mk]
    · simp [Mem.writeSized, Mem.write16, Mem.writeBytes,
        extractLsb'_eq_bv64Byte 16 (by decide) vr 0 (by decide),
        extractLsb'_eq_bv64Byte 16 (by decide) vr 1 (by decide), mk]
  | W32 =>
    refine hfinish [mk 0, mk 1, mk 2, mk 3] rfl
      (by simp [hmk 0 (by decide), hmk 1 (by decide), hmk 2 (by decide), hmk 3 (by decide)]) (fun a => ?_) ?_ rfl
    · rw [FastMem.writeSized, FastMem.write32_agrees hcm, FastMem.writeBytesSlow_agrees hcm, Mem.write32]
      simp [Mem.writeBytes, BitVec.add_assoc, mk,
        extractLsb'_eq_bv64Byte 32 (by decide) vc 0 (by decide), extractLsb'_eq_bv64Byte 32 (by decide) vc 1 (by decide),
        extractLsb'_eq_bv64Byte 32 (by decide) vc 2 (by decide), extractLsb'_eq_bv64Byte 32 (by decide) vc 3 (by decide)]
    · simp [Mem.writeSized, Mem.write32, Mem.writeBytes, BitVec.add_assoc, mk,
        extractLsb'_eq_bv64Byte 32 (by decide) vr 0 (by decide), extractLsb'_eq_bv64Byte 32 (by decide) vr 1 (by decide),
        extractLsb'_eq_bv64Byte 32 (by decide) vr 2 (by decide), extractLsb'_eq_bv64Byte 32 (by decide) vr 3 (by decide)]
  | X64 =>
    refine hfinish [mk 0, mk 1, mk 2, mk 3, mk 4, mk 5, mk 6, mk 7] rfl
      (by simp [hmk 0 (by decide), hmk 1 (by decide), hmk 2 (by decide), hmk 3 (by decide),
                hmk 4 (by decide), hmk 5 (by decide), hmk 6 (by decide), hmk 7 (by decide)]) (fun a => ?_) ?_ rfl
    · rw [FastMem.writeSized, FastMem.write64_agrees hcm, FastMem.writeBytesSlow_agrees hcm, Mem.write64]
      simp [Mem.writeBytes, BitVec.add_assoc, mk,
        hex64 vc 0 (by decide), hex64 vc 1 (by decide), hex64 vc 2 (by decide), hex64 vc 3 (by decide),
        hex64 vc 4 (by decide), hex64 vc 5 (by decide), hex64 vc 6 (by decide), hex64 vc 7 (by decide)]
    · simp [Mem.writeSized, Mem.write64, Mem.writeBytes, BitVec.add_assoc, mk,
        hex64 vr 0 (by decide), hex64 vr 1 (by decide), hex64 vr 2 (by decide), hex64 vr 3 (by decide),
        hex64 vr 4 (by decide), hex64 vr 5 (by decide), hex64 vr 6 (by decide), hex64 vr 7 (by decide)]

theorem setMem_setMem (fs : FastState) (fm1 fm2 : FastMem) :
    (fs.setMem fm1).setMem fm2 = fs.setMem fm2 := by
  rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rcases fm1 with ⟨_,_,_⟩; rcases fm2 with ⟨_,_,_⟩; rfl

theorem writeSimdSized_agrees_of_loc {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {loc : AddrLoc} (sz : SimdMemSize)
    (hval : loc.Valid st.rm.regions sz.bytes)
    (hcw : st.fs.mem.canWrite loc.canonAddr sz.bytes = true)
    {vc vr : BitVec 128} {vt : VRegTag} (hvt : VRegTag.Agrees env vc vr vt) :
    let fm' := st.fs.mem.writeSimdSized sz loc.canonAddr vc
    let m' := s.mem.writeSimdSized sz (loc.realAddr env) vr
    let mt' := writeSimdMemVRegTag st.rm.memTags loc.canonAddr sz vt
    RelocAgrees { fs := st.fs.setMem fm', rm := { st.rm with memTags := mt' } } env (s.setMem m') ∧
    s.mem.KeepsFrozen m' ∧ (∀ a, fm'.perm a = st.fs.mem.perm a) := by
  have htr : ∀ (k : Nat), k ≤ 64 → ∀ (v : BitVec 128), (v.truncate 64).truncate k = v.truncate k := by
    intro k hk v; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi, show i < 64 by omega]
  have hex0 : ∀ v : BitVec 128, v.extractLsb' 0 64 = v.truncate 64 := fun v => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
  have hex64 : ∀ v : BitVec 128, v.extractLsb' 64 64 = (v >>> 64).truncate 64 := fun v => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
  cases sz with
  | B8 => simpa [FastMem.writeSimdSized, Mem.writeSimdSized, FastMem.writeSized, Mem.writeSized,
      writeSimdMemVRegTag, htr 8 (by decide)] using writeSized_agrees_of_loc hag .B8 hval hcw hvt.1
  | H16 => simpa [FastMem.writeSimdSized, Mem.writeSimdSized, FastMem.writeSized, Mem.writeSized,
      writeSimdMemVRegTag, htr 16 (by decide)] using writeSized_agrees_of_loc hag .H16 hval hcw hvt.1
  | S32 => simpa [FastMem.writeSimdSized, Mem.writeSimdSized, FastMem.writeSized, Mem.writeSized,
      writeSimdMemVRegTag, htr 32 (by decide)] using writeSized_agrees_of_loc hag .W32 hval hcw hvt.1
  | D64 => simpa [FastMem.writeSimdSized, Mem.writeSimdSized, FastMem.writeSized, Mem.writeSized,
      writeSimdMemVRegTag] using writeSized_agrees_of_loc hag .X64 hval hcw hvt.1
  | Q128 =>
    have hcw0 : st.fs.mem.canWrite loc.canonAddr 8 = true := by
      simpa using canWrite_subrange hcw (k := 0) (m := 8) (by decide)
    have h0 := writeSized_agrees_of_loc hag .X64 (hval.mono (by decide)) hcw0 hvt.1
    dsimp only [FastMem.writeSized, Mem.writeSized] at h0
    have hcw1 : (st.fs.mem.write64 loc.canonAddr (vc.truncate 64)).canWrite (loc.shift 8).canonAddr 8 = true := by
      rw [canWrite_step_of_perm h0.2.2, AddrLoc.canonAddr_shift]
      exact canWrite_subrange hcw (k := 8) (m := 8) (by decide)
    have h1 := writeSized_agrees_of_loc h0.1 .X64 (hval.shift_valid (n1 := 8) (n2 := 8)) hcw1 hvt.2
    dsimp only [FastMem.writeSized, Mem.writeSized] at h1
    rw [AddrLoc.canonAddr_shift, AddrLoc.realAddr_shift, setMem_setMem] at h1
    dsimp only [FastMem.writeSimdSized, Mem.writeSimdSized, FastMem.write128, Mem.write128, writeSimdMemVRegTag]
    rw [hex0 vc, hex64 vc, hex0 vr, hex64 vr]
    exact ⟨h1.1, keepsFrozen_trans h0.2.1 h1.2.1, fun a => (h1.2.2 a).trans (h0.2.2 a)⟩

theorem writeSimdMemVRegTag_concrete (mt : MemTags) (ea : BitVec 64) (sz : SimdMemSize) :
    writeSimdMemVRegTag mt ea sz .concrete = clearMemTagsLoop mt ea sz.bytes := by
  cases sz with
  | B8 | H16 | S32 | D64 => exact writeMemRegTag_concrete_eq mt ea _
  | Q128 =>
    simp only [writeSimdMemVRegTag, VRegTag.lo, VRegTag.hi, writeMemRegTag_concrete_eq]
    exact clearMemTagsLoop_add mt ea 8 8

/-! ## Multi-Register SIMD Load / Store and 64-Byte Cache-Line Zeroing -/

@[expose] def relocSimdLoadRegs (sz : SimdMemSize) (fm : FastMem) :
    Nat → BitVec 5 → BitVec 64 → RelocState → RelocState
  | 0, _, _, st => st
  | k + 1, vt, ea, st =>
    relocSimdLoadRegs sz fm k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (relocWriteVReg128 st vt (fm.readSimdSized sz ea) .concrete)

theorem relocSimdLoadRegs_agrees (sz : SimdMemSize) :
    ∀ (k : Nat) (vt : BitVec 5) {loc : AddrLoc} {st : RelocState} {env : Nat → BitVec 64} {s : State},
      RelocAgrees st env s →
      loc.Valid st.rm.regions (k * sz.bytes) →
      st.fs.mem.canRead loc.canonAddr (k * sz.bytes) = true →
      allConcreteMemTags st.rm.memTags loc.canonAddr (k * sz.bytes) = true →
      RelocAgrees (relocSimdLoadRegs sz st.fs.mem k vt loc.canonAddr st) env
        (simdLoadRegs sz s.mem k vt (loc.realAddr env) s) ∧
      (simdLoadRegs sz s.mem k vt (loc.realAddr env) s).mem = s.mem
  | 0, _, _, _, _, _, hag, _, _, _ => ⟨hag, rfl⟩
  | k + 1, vt, loc, st, env, s, hag, hval, hcr, hconc => by
    rcases st with ⟨⟨rg, sp, pc, ps, fm, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩, rm⟩
    have hmul : (k + 1) * sz.bytes = sz.bytes + k * sz.bytes := by rw [Nat.succ_mul, Nat.add_comm]
    have hval1 : loc.Valid rm.regions sz.bytes := hval.mono (by omega)
    have hcr1 : fm.canRead loc.canonAddr sz.bytes = true := by
      simpa using canRead_subrange hcr (k := 0) (m := sz.bytes) (by omega)
    have hconc_split : ∀ (mt : MemTags) (ea : BitVec 64) (a b : Nat),
        allConcreteMemTags mt ea (a + b) =
        (allConcreteMemTags mt ea a && allConcreteMemTags mt (ea + BitVec.ofNat 64 a) b) := by
      intro mt ea a b
      induction a generalizing ea with
      | zero => simp [allConcreteMemTags]
      | succ a ih =>
        rw [Nat.succ_add, allConcreteMemTags, allConcreteMemTags, ih (ea + 1#64), Bool.and_assoc]
        congr 2; rw [bv64_add_ofNat_add]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_comm]
    have hconc1 : allConcreteMemTags rm.memTags loc.canonAddr sz.bytes = true := by
      rw [hmul, hconc_split] at hconc; exact (Bool.and_eq_true _ _ |>.mp hconc).1
    have hconc2 : allConcreteMemTags rm.memTags (loc.shift sz.bytes).canonAddr (k * sz.bytes) = true := by
      rw [AddrLoc.canonAddr_shift]; rw [hmul, hconc_split] at hconc
      exact (Bool.and_eq_true _ _ |>.mp hconc).2
    have hval2 : (loc.shift sz.bytes).Valid rm.regions (k * sz.bytes) := (hmul ▸ hval).shift_valid
    have hcr2 : fm.canRead (loc.shift sz.bytes).canonAddr (k * sz.bytes) = true := by
      rw [AddrLoc.canonAddr_shift]; exact canRead_subrange hcr (k := sz.bytes) (m := k * sz.bytes) (by omega)
    have hrd := readSimdSized_concrete_eq_of_loc hag.envValid hag.memAgrees sz hval1 hcr1 hconc1
    have hw := relocWriteVReg128_agrees hag vt (vregTag_agrees_concrete_iff.mpr hrd)
    have hreg : (setVRegTag rm vt .concrete).regions = rm.regions := by
      dsimp only [setVRegTag]; split <;> simp [withForcedVRegTag_eq, Symbolic.BugInjection.Proofs.CliExec.RadixMemAux.withForcedBinTree_eq]
    have hmt : (setVRegTag rm vt .concrete).memTags = rm.memTags := by
      dsimp only [setVRegTag]; split <;> simp [withForcedVRegTag_eq, Symbolic.BugInjection.Proofs.CliExec.RadixMemAux.withForcedBinTree_eq]
    dsimp only [relocWriteVReg128, FastState.writeVReg128] at hw ⊢
    have hih := relocSimdLoadRegs_agrees sz k (vt + 1#5) (loc := loc.shift sz.bytes) hw
      (by simpa [hreg] using hval2) hcr2 (by simpa [hmt] using hconc2)
    rw [AddrLoc.canonAddr_shift, AddrLoc.realAddr_shift] at hih
    exact hih

theorem simdStoreRegs_concrete_agrees_of_loc (sz : SimdMemSize) {rdF rdS : BitVec 5 → BitVec 128} :
    ∀ (k : Nat) (vt : BitVec 5) {loc : AddrLoc} {st : RelocState} {env : Nat → BitVec 64} {s : State},
      RelocAgrees st env s →
      loc.Valid st.rm.regions (k * sz.bytes) →
      st.fs.mem.canWrite loc.canonAddr (k * sz.bytes) = true →
      (∀ j < k, rdF (vt + BitVec.ofNat 5 j) = rdS (vt + BitVec.ofNat 5 j)) →
      let fm' := fastSimdStoreRegs sz rdF k vt loc.canonAddr st.fs.mem
      let m' := simdStoreRegs sz rdS k vt (loc.realAddr env) s.mem
      let mt' := clearMemTagsLoop st.rm.memTags loc.canonAddr (k * sz.bytes)
      RelocAgrees { fs := st.fs.setMem fm', rm := { st.rm with memTags := mt' } } env (s.setMem m') ∧
      s.mem.KeepsFrozen m' ∧ (∀ a, fm'.perm a = st.fs.mem.perm a)
  | 0, _, _, st, _, s, hag, _, _, _ => by
    rcases st with ⟨⟨_,_,_,_,⟨_,_,_⟩,_,_,_,_,_,_,_,_,_,_⟩, ⟨_,_,_,_,_⟩⟩
    cases s
    rw [Nat.zero_mul]
    dsimp only [fastSimdStoreRegs, simdStoreRegs, clearMemTagsLoop,
      FastState.setMem, CpuState.setMem]
    exact ⟨hag, keepsFrozen_refl _, fun _ => rfl⟩
  | k + 1, vt, loc, st, env, s, hag, hval, hcw, hrd => by
    have hmul : (k + 1) * sz.bytes = sz.bytes + k * sz.bytes := by rw [Nat.succ_mul, Nat.add_comm]
    have hcw1 : st.fs.mem.canWrite loc.canonAddr sz.bytes = true := by
      simpa using canWrite_subrange hcw (k := 0) (m := sz.bytes) (by omega)
    have hv0 : rdF vt = rdS vt := by simpa using hrd 0 (by omega)
    set fm1 := st.fs.mem.writeSimdSized sz loc.canonAddr (rdF vt)
    set m1 := s.mem.writeSimdSized sz (loc.realAddr env) (rdS vt)
    have h0 := writeSimdSized_agrees_of_loc hag sz (hval.mono (by omega)) hcw1
      (vregTag_agrees_concrete_iff.mpr hv0.symm)
    dsimp only at h0
    have hcw2 : fm1.canWrite (loc.shift sz.bytes).canonAddr (k * sz.bytes) = true := by
      rw [canWrite_step_of_perm h0.2.2, AddrLoc.canonAddr_shift]
      exact canWrite_subrange hcw (k := sz.bytes) (m := k * sz.bytes) (by omega)
    have hrd' : ∀ j < k, rdF (vt + 1#5 + BitVec.ofNat 5 j) = rdS (vt + 1#5 + BitVec.ofNat 5 j) := by
      intro j hj
      have hadd : vt + 1#5 + BitVec.ofNat 5 j = vt + BitVec.ofNat 5 (j + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.add_comm]
      rw [hadd]; exact hrd (j + 1) (by omega)
    have h1 := simdStoreRegs_concrete_agrees_of_loc sz k (vt + 1#5) (loc := loc.shift sz.bytes)
      h0.1 ((hmul ▸ hval).shift_valid) hcw2 hrd'
    dsimp only at h1
    rw [AddrLoc.canonAddr_shift, AddrLoc.realAddr_shift, setMem_setMem,
      writeSimdMemVRegTag_concrete, clearMemTagsLoop_add, ← hmul] at h1
    exact ⟨h1.1, keepsFrozen_trans h0.2.1 h1.2.1, fun a => (h1.2.2 a).trans (h0.2.2 a)⟩

private theorem relocAgrees_congr_memTags {st : RelocState} {env : Nat → BitVec 64} {s : State}
    {fm' : FastMem} {m' : Memory} {mt1 mt2 : MemTags}
    (hag : RelocAgrees { fs := st.fs.setMem fm', rm := { st.rm with memTags := mt1 } } env (s.setMem m'))
    (heq : ∀ a, getMemByteTag mt2 a = getMemByteTag mt1 a) :
    RelocAgrees { fs := st.fs.setMem fm', rm := { st.rm with memTags := mt2 } } env (s.setMem m') :=
  { hag with
    memAgrees := {
      live_region := fun r hr hl o ho => by rw [heq]; exact hag.memAgrees.live_region r hr hl o ho,
      non_region_base := fun a hn hl => by rw [heq]; exact hag.memAgrees.non_region_base a hn hl,
      non_region_upper := hag.memAgrees.non_region_upper } }

theorem writeZero64_agrees_of_loc {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {loc : AddrLoc}
    (hval : loc.Valid st.rm.regions 64) (halign : loc.canonAddr.toNat % 64 = 0)
    (hcw : st.fs.mem.canWrite loc.canonAddr 64 = true) :
    let fm4 := fastSimdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 loc.canonAddr st.fs.mem
    let m4 := simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 (loc.realAddr env) s.mem
    RelocAgrees
      { fs := st.fs.setMem fm4
        rm := { st.rm with memTags := clearMemTagLine64 st.rm.memTags (loc.canonAddr.toNat / 64) } }
      env (s.setMem m4) ∧ s.mem.KeepsFrozen m4 := by
  have hst := simdStoreRegs_concrete_agrees_of_loc .Q128 (rdF := fun _ => 0#128) (rdS := fun _ => 0#128)
    4 0#5 hag hval hcw (fun _ _ => rfl)
  dsimp only [SimdMemSize.bytes] at hst
  rw [show (4 : Nat) * 16 = 64 by decide] at hst
  have hca_lt : loc.canonAddr.toNat + 64 < 2 ^ 64 := by
    have hbase : BASE_VA_LIMIT = 2 ^ 47 := rfl; have hul : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl
    cases loc with
    | base ea => dsimp only [AddrLoc.canonAddr, AddrLoc.Valid] at *; omega
    | region r canonEa off =>
      obtain ⟨hr, _, hca, hsz⟩ := hval
      have hent := hag.regionsValid.entries r hr
      dsimp only [AddrLoc.canonAddr] at *
      have hnat : canonEa.toNat = st.rm.regions[r].canonBase.toNat + off := by
        rw [hca]; exact bv64_add_ofNat_toNat (by omega)
      omega
  have hmt_eq : ∀ a : BitVec 64,
      getMemByteTag (clearMemTagLine64 st.rm.memTags (loc.canonAddr.toNat / 64)) a =
      getMemByteTag (clearMemTagsLoop st.rm.memTags loc.canonAddr 64) a := by
    intro a
    have hli : loc.canonAddr.toNat / 64 < 2 ^ 58 := by omega
    have hget_clr : ∀ (mt : MemTags) (ea : BitVec 64) (n : Nat), ea.toNat + n < 2 ^ 64 →
        getMemByteTag (clearMemTagsLoop mt ea n) a =
          if ea.toNat ≤ a.toNat ∧ a.toNat < ea.toNat + n then .concrete else getMemByteTag mt a := by
      intro mt ea n
      induction n generalizing mt ea with
      | zero =>
        intro _; simp only [clearMemTagsLoop, Nat.add_zero]
        split
        · omega
        · rfl
      | succ n ih =>
        intro hb; have hea1 : (ea + 1#64).toNat = ea.toNat + 1 := bv64_add_ofNat_toNat (by omega)
        rw [clearMemTagsLoop, ih _ _ (by omega)]
        by_cases ha_eq : a = ea
        · rw [ha_eq]
          simp only [show ¬ ((ea + 1#64).toNat ≤ ea.toNat ∧ ea.toNat < (ea + 1#64).toNat + n) by omega,
            show ea.toNat ≤ ea.toNat ∧ ea.toNat < ea.toNat + (n + 1) by omega, and_self, ↓reduceIte,
            getMemByteTag_setMemByteTag_same]
        · have hne : a.toNat ≠ ea.toNat := fun h => ha_eq (BitVec.eq_of_toNat_eq h)
          rw [getMemByteTag_setMemByteTag_ne _ (Ne.symm ha_eq)]
          have hiff : ((ea + 1#64).toNat ≤ a.toNat ∧ a.toNat < (ea + 1#64).toNat + n) ↔
              (ea.toNat ≤ a.toNat ∧ a.toNat < ea.toNat + (n + 1)) := by omega
          simp only [hiff]
    rw [getMemByteTag_clearMemTagLine64 _ _ hli, hget_clr _ _ 64 hca_lt]
    have hiff : a.toNat / 64 = loc.canonAddr.toNat / 64 ↔
        (loc.canonAddr.toNat ≤ a.toNat ∧ a.toNat < loc.canonAddr.toNat + 64) := by omega
    simp only [hiff]
  exact ⟨relocAgrees_congr_memTags hst.1 hmt_eq, hst.2.1⟩

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemWrite
