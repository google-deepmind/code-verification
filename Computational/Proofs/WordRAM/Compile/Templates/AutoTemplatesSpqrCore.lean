/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse -- proof-setup: allow-public-import

/-!
# Composable `SpqrCoreInv` Frame & Patch Engine (`Templates/AutoTemplatesSpqrCore`)

Untrusted proof-compression helpers shared across `SpqrStateParse{KeyDet,ValDet,Prologue,Post}`.
Replaces repeated 26-field `SpqrCoreInv` record literals, cascading `KeyTableAt_upd` /
`SpqrV1MemRel_upd_nonV1` / `MsgStkMem_upd` chains, and manual register-preservation loops with
general memory-agreement and reflective `AvoidRegs` lemmas.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrCore

open _root_.MainSecurity (RAMCfg RAMInstr)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp)
open Computational.Proofs.WordRAM.Compile.Prims (execs execs_queries)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
  (AvoidRegs RegOnlyAvoid execs_avoidRegs execs_regOnly)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef SliceChain SpqrMState)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse
  (rW rMask rPtr rBuf rRem rEnd rPos rDepth rMode rAcc rShift t1 t2 t3 SmBufSync smBufSync_of_eq)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse
  (KeyTableAt MsgStkMem SpqrV1MemRel SpqrCoreInv isV1ScalarSlot rowOf encMT encCtx)

/-- Core register list preserved by pure scratch/dispatch blocks in `SpqrStateParse*`. -/
@[expose] def spqrCoreRegs : List (Fin numRegs) :=
  [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rMode, rAcc, rShift]

/-- All non-temp registers (`u.val < 13`, i.e. everything except `t1, t2, t3`). -/
@[expose] def spqrNonTempRegs : List (Fin numRegs) :=
  [regHp, regFp, rW, rMask, rPtr, rBuf, rRem, rEnd, rPos, rDepth, rMode, rAcc, rShift]

theorem spqrNonTemp_mem_iff (u : Fin numRegs) : u.val < 13 ↔ u ∈ spqrNonTempRegs := by
  fin_cases u <;> decide

theorem execs_keep_lt13 {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (hA : AvoidRegs spqrNonTempRegs code = true) :
    ∀ u : Fin numRegs, u.val < 13 → (execs code c).data.regs u = c.data.regs u :=
  fun u hu => execs_avoidRegs spqrNonTempRegs code c hA u ((spqrNonTemp_mem_iff u).mp hu)

theorem execs_keep_lt13_neMode {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (hA : AvoidRegs [regHp, regFp, rW, rMask, rPtr, rBuf, rRem, rEnd, rPos, rDepth, rAcc, rShift]
      code = true) :
    ∀ u : Fin numRegs, u.val < 13 → u ≠ rMode → (execs code c).data.regs u = c.data.regs u := by
  intro u hu hne
  have hm : u ∈ [regHp, regFp, rW, rMask, rPtr, rBuf, rRem, rEnd, rPos, rDepth, rAcc, rShift] := by
    fin_cases u <;> simp_all [rMode, regHp, regFp]
  exact execs_avoidRegs _ code c hA u hm

theorem smBufSync_avoid {w x pos : Nat} {m0 : Nat → Nat} {code : List (RAMInstr numRegs)}
    {c : RAMCfg numRegs} (hs : SmBufSync w x m0 pos c)
    (hA : AvoidRegs [rPtr, rBuf, rRem] code = true) :
    SmBufSync w x m0 pos (execs code c) :=
  smBufSync_of_eq hs
    (execs_avoidRegs [rPtr, rBuf, rRem] code c hA rPtr (by decide))
    (execs_avoidRegs [rPtr, rBuf, rRem] code c hA rBuf (by decide))
    (execs_avoidRegs [rPtr, rBuf, rRem] code c hA rRem (by decide))

/-! ## General memory-agreement preservation for `KeyTableAt`, `MsgStkMem`, `SliceChain`, `SpqrV1MemRel` -/

theorem KeyTableAt_of_agree {m1 m2 : Nat → Nat} {hp auxBase : Nat}
    (htbl : KeyTableAt m1 hp auxBase)
    (hag : ∀ a, (hp + 118 ≤ a ∧ a ≤ hp + 129) ∨ a = hp + 254 ∨ a = hp + 255 ∨ auxBase ≤ a →
      m2 a = m1 a) :
    KeyTableAt m2 hp auxBase where
  aux_cached := (hag _ (Or.inl ⟨le_rfl, by omega⟩)).trans htbl.aux_cached
  unk_cached := (hag _ (Or.inr (Or.inl rfl))).trans htbl.unk_cached
  uc_cached  := (hag _ (Or.inr (Or.inr (Or.inl rfl)))).trans htbl.uc_cached
  unk_cells wt hwt := (hag _ (Or.inr (Or.inr (Or.inr (by omega))))).trans (htbl.unk_cells wt hwt)
  key_cells r key hr hk :=
    (hag _ (Or.inr (Or.inr (Or.inr (by omega))))).trans (htbl.key_cells r key hr hk)
  meta_cells r hr := (hag _ (Or.inr (Or.inr (Or.inr (by omega))))).trans (htbl.meta_cells r hr)
  flag_cells r h1 h5 :=
    (hag _ (Or.inr (Or.inr (Or.inr (by omega))))).trans (htbl.flag_cells r h1 h5)
  chk_ptrs vt h1 h11 := (hag _ (Or.inl ⟨by omega, by omega⟩)).trans (htbl.chk_ptrs vt h1 h11)
  uc_ptrs vt h11 := (hag _ (Or.inr (Or.inr (Or.inr (by omega))))).trans (htbl.uc_ptrs vt h11)

theorem MsgStkMem_of_agree {m1 m2 : Nat → Nat} {hp auxBase vt : Nat} :
    ∀ {stk : List (Nat × Nat)},
      MsgStkMem m1 hp auxBase vt stk →
      (∀ a, hp + 104 ≤ a → a < hp + 104 + 2 * stk.length → m2 a = m1 a) →
      MsgStkMem m2 hp auxBase vt stk
  | [], _, _ => trivial
  | (_, _) :: rest, ⟨h1, h2, h3⟩, hag =>
    ⟨(hag _ (by omega) (by simp)).trans h1,
     (hag _ (by omega) (by simp; omega)).trans h2,
     MsgStkMem_of_agree h3 (fun a ha1 ha2 => hag a ha1 (by simp; omega))⟩

theorem SliceChain_of_agree {m1 m2 : Nat → Nat} {lo hi : Nat}
    (hag : ∀ a, lo ≤ a → a < hi → m2 a = m1 a) :
    ∀ {ptr : Nat} {xs : List SliceRef},
      SliceChain m1 lo hi ptr xs → SliceChain m2 lo hi ptr xs
  | _, [], h => h
  | ptr, _ :: _, ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, h2,
     (hag _ h1 (by omega)).trans h3,
     (hag _ (by omega) (by omega)).trans h4,
     by rw [hag (ptr + 2) (by omega) (by omega)]; exact SliceChain_of_agree hag h5⟩

theorem SpqrV1MemRel_of_agree {m1 m2 : Nat → Nat} {hp hpDyn : Nat} {s1 s2 : SpqrMState}
    (hv1 : SpqrV1MemRel m1 hp hpDyn s1)
    (hag : ∀ a, a = hp ∨ (hp + 80 ≤ a ∧ a ≤ hp + 103) ∨
        (hp + 131 ≤ a ∧ a ≤ hp + 152) ∨ (hp + 256 ≤ a ∧ a < hpDyn) → m2 a = m1 a)
    (hpos : s1.pos ≤ s2.pos := by exact le_rfl)
    (hsl80 : s2.slots 80 = s1.slots 80 := by rfl)
    (hsl81 : s2.slots 81 = s1.slots 81 := by rfl)
    (hslSc : ∀ k, isV1ScalarSlot k → s2.slots k = s1.slots k := by intros; rfl)
    (hsl95 : s2.slots 95 = s1.slots 95 := by rfl)
    (hsl99 : s2.slots 99 = s1.slots 99 := by rfl)
    (hep : s2.encPtsRev = s1.encPtsRev := by rfl)
    (hepo : s2.encPolysRev = s1.encPolysRev := by rfl)
    (hdp : s2.decPtsRev = s1.decPtsRev := by rfl) :
    SpqrV1MemRel m2 hp hpDyn s2 := by
  have hhp : m2 hp = m1 hp := hag hp (Or.inl rfl)
  have hsc : ∀ a, hp + 80 ≤ a → a ≤ hp + 103 → m2 a = m1 a :=
    fun a h1 h2 => hag a (Or.inr (Or.inl ⟨h1, h2⟩))
  have hst : ∀ a, hp + 131 ≤ a → a ≤ hp + 152 → m2 a = m1 a :=
    fun a h1 h2 => hag a (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  have hch : ∀ a, hp + 256 ≤ a → a < hpDyn → m2 a = m1 a :=
    fun a h1 h2 => hag a (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
  refine
    { gen_pos   := by rw [hhp]; exact ⟨hv1.gen_pos.1, le_trans hv1.gen_pos.2 (by omega)⟩
      slot80    := by rw [hsc _ (by omega) (by omega), hsl80]; exact hv1.slot80
      slot81    := by rw [hsc _ (by omega) (by omega), hsl81]; exact hv1.slot81
      stamps_le := fun k hk1 hk2 => by
        rw [hst _ (by omega) (by omega), hhp]; exact hv1.stamps_le k hk1 hk2
      scalars   := fun k hk => by
        have hk_rng : 82 ≤ k ∧ k ≤ 103 := by unfold isV1ScalarSlot at hk; omega
        rw [hst _ (by omega) (by omega), hhp, hsc _ (by omega) (by omega), hslSc k hk]
        exact hv1.scalars k hk
      enc_le    := by rw [hsc _ (by omega) (by omega), hhp]; exact hv1.enc_le
      enc_on    := fun h95 => by
        rw [hsl95] at h95
        obtain ⟨he, hc1, hc2⟩ := hv1.enc_on h95
        rw [hsc _ (by omega) (by omega), hhp, hsc _ (by omega) (by omega),
          hsc _ (by omega) (by omega), hep, hepo]
        exact ⟨he, SliceChain_of_agree hch hc1, SliceChain_of_agree hch hc2⟩
      enc_off   := fun h95 => by
        rw [hsl95] at h95
        rw [hsc _ (by omega) (by omega), hhp, hsc _ (by omega) (by omega),
          hsc _ (by omega) (by omega)]
        exact hv1.enc_off h95
      dec_le    := by rw [hsc _ (by omega) (by omega), hhp]; exact hv1.dec_le
      dec_on    := fun h99 => by
        rw [hsl99] at h99
        obtain ⟨hd, hc3⟩ := hv1.dec_on h99
        rw [hsc _ (by omega) (by omega), hhp, hsc _ (by omega) (by omega), hdp]
        exact ⟨hd, SliceChain_of_agree hch hc3⟩
      dec_off   := fun h99 => by
        rw [hsl99] at h99
        rw [hsc _ (by omega) (by omega), hhp, hsc _ (by omega) (by omega)]
        exact hv1.dec_off h99 }

/-! ## Master `SpqrCoreInv` frame & patch builders -/

/-- Reflective preservation of `SpqrCoreInv` for any pure register-temp straight-line code. -/
theorem spqrCore_regOnly {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem)
    (hR : RegOnlyAvoid spqrCoreRegs code = true) :
    SpqrCoreInv w fp hp x topEnd q0 m0 s
      (execs code c).queries (execs code c).data.regs (execs code c).data.mem := by
  obtain ⟨hm, hr⟩ := execs_regOnly spqrCoreRegs code c hR
  exact
    { queries_eq := (execs_queries code c).trans hc.queries_eq
      reg_hp     := (hr regHp (by decide)).trans hc.reg_hp
      hp_dyn_lo  := by rw [hr regFp (by decide)]; exact hc.hp_dyn_lo
      hp_dyn_hi  := by rw [hr regFp (by decide)]; exact hc.hp_dyn_hi
      reg_w      := (hr rW (by decide)).trans hc.reg_w
      reg_mask   := (hr rMask (by decide)).trans hc.reg_mask
      reg_end    := (hr rEnd (by decide)).trans hc.reg_end
      reg_pos    := (hr rPos (by decide)).trans hc.reg_pos
      reg_depth  := (hr rDepth (by decide)).trans hc.reg_depth
      reg_mode   := (hr rMode (by decide)).trans hc.reg_mode
      reg_acc    := (hr rAcc (by decide)).trans hc.reg_acc
      reg_shift  := (hr rShift (by decide)).trans hc.reg_shift
      mem_low    := by rw [hm]; exact hc.mem_low
      vn_slots   := by rw [hm]; exact hc.vn_slots
      ch_slots   := by rw [hm]; exact hc.ch_slots
      acc_slot   := by rw [hm]; exact hc.acc_slot
      err_slot   := by rw [hm]; exact hc.err_slot
      saved_ctx  := by rw [hm]; exact hc.saved_ctx
      top_slot   := by rw [hm]; exact hc.top_slot
      fp_slot    := by rw [hm]; exact hc.fp_slot
      link_slot  := by rw [hm]; exact hc.link_slot
      x1_slot    := by rw [hm]; exact hc.x1_slot
      msg_stk    := by rw [hm]; exact hc.msg_stk
      grp_stk    := by rw [hm]; exact hc.grp_stk
      v1_rel     := by rw [hm, hr regFp (by decide)]; exact hc.v1_rel
      tbl_rel    := by rw [hm]; exact hc.tbl_rel }

/-- General `SpqrCoreInv` transfer when memory is unchanged (`m' = m`) and core registers/fields
move from `s` to `s'`. Every unchanged state field defaults to `rfl`. -/
theorem spqrCore_sameMem {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s s' : SpqrMState}
    {q q' : Nat} {r r' : Fin numRegs → Nat} {m m' : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q r m)
    (hq : q' = q) (hm : m' = m)
    (hHp : r' regHp = r regHp) (hFp : r' regFp = r regFp)
    (hW : r' rW = r rW) (hMask : r' rMask = r rMask)
    (hEnd : r' rEnd = hp + 104 + 2 * s'.msgDepth)
    (hPos : r' rPos = s'.pos) (hDep : r' rDepth = s'.curEnd)
    (hMode : r' rMode = encMT (hp + 400 + 3 * topEnd) s')
    (hAcc : r' rAcc = encCtx (hp + 400 + 3 * topEnd) s')
    (hSh : r' rShift = s'.shift)
    (hPosLe : s.pos ≤ s'.pos := by exact le_rfl)
    (hSl : s'.slots = s.slots := by rfl)
    (hAccV : s'.acc = s.acc := by rfl)
    (hErr : s'.err = s.err := by rfl)
    (hSaved : s'.grpDepth ≠ 0 →
      m (hp + 113) = (hp + 400 + 3 * topEnd) + 128 * rowOf s'.ctx (s'.slots 81) := by
      intro h; exact hc.saved_ctx h)
    (hLink : s'.curLinkIdx = s.curLinkIdx := by rfl)
    (hMsg : MsgStkMem m hp (hp + 400 + 3 * topEnd) (s'.slots 81) s'.msgStk := by
      exact hc.msg_stk)
    (hGrp : ∀ j, 1 ≤ j → j ≤ s'.grpDepth →
      m (hp + 152 + j) = ((s'.grpStk.getD (s'.grpDepth - j) 0) <<< 3) ||| 4 := by
      exact hc.grp_stk)
    (hep : s'.encPtsRev = s.encPtsRev := by rfl)
    (hepo : s'.encPolysRev = s.encPolysRev := by rfl)
    (hdp : s'.decPtsRev = s.decPtsRev := by rfl) :
    SpqrCoreInv w fp hp x topEnd q0 m0 s' q' r' m' where
  queries_eq := hq.trans hc.queries_eq
  reg_hp     := hHp.trans hc.reg_hp
  hp_dyn_lo  := by rw [hFp]; exact hc.hp_dyn_lo
  hp_dyn_hi  := by rw [hFp]; exact le_trans hc.hp_dyn_hi (by omega)
  reg_w      := hW.trans hc.reg_w
  reg_mask   := hMask.trans hc.reg_mask
  reg_end    := hEnd
  reg_pos    := hPos
  reg_depth  := hDep
  reg_mode   := hMode
  reg_acc    := hAcc
  reg_shift  := hSh
  mem_low    := by rw [hm]; exact hc.mem_low
  vn_slots   := by rw [hm, hSl]; exact hc.vn_slots
  ch_slots   := by rw [hm, hSl]; exact hc.ch_slots
  acc_slot   := by rw [hm, hAccV]; exact hc.acc_slot
  err_slot   := by rw [hm, hErr]; exact hc.err_slot
  saved_ctx  := by rw [hm]; exact hSaved
  top_slot   := by rw [hm]; exact hc.top_slot
  fp_slot    := by rw [hm]; exact hc.fp_slot
  link_slot  := by rw [hm, hLink]; exact hc.link_slot
  x1_slot    := by rw [hm]; exact hc.x1_slot
  msg_stk    := by rw [hm]; exact hMsg
  grp_stk    := by rw [hm]; exact hGrp
  v1_rel     := by
    rw [hm, hFp]
    exact SpqrV1MemRel_of_agree hc.v1_rel (fun _ _ => rfl) hPosLe
      (congrFun hSl 80) (congrFun hSl 81) (fun k _ => congrFun hSl k)
      (congrFun hSl 95) (congrFun hSl 99) hep hepo hdp
  tbl_rel    := by rw [hm]; exact hc.tbl_rel

/-- General `SpqrCoreInv` transfer when memory agrees with `m` outside a write set `Mod`,
automatically preserving `mem_low`, `top_slot`, `fp_slot`, `x1_slot`, and `tbl_rel`. -/
theorem spqrCore_updMem {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s s' : SpqrMState}
    {q q' : Nat} {r r' : Fin numRegs → Nat} {m m' : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q r m)
    (Mod : Nat → Prop) (hag : ∀ a, ¬ Mod a → m' a = m a)
    (hMod_hi : ∀ a, Mod a → hp ≤ a)
    (hMod_fixed : ∀ a, Mod a → a ≠ hp + 114 ∧ a ≠ hp + 115 ∧ a ≠ hp + 117)
    (hMod_tbl : ∀ a, Mod a →
      ¬ ((hp + 118 ≤ a ∧ a ≤ hp + 129) ∨ a = hp + 254 ∨ a = hp + 255 ∨
        hp + 400 + 3 * topEnd ≤ a))
    (hq : q' = q)
    (hHp : r' regHp = hp)
    (hFpLo : hp + 256 ≤ r' regFp) (hFpHi : r' regFp ≤ hp + 256 + 3 * s'.pos)
    (hW : r' rW = w) (hMask : r' rMask = 2 ^ w - 1)
    (hEnd : r' rEnd = hp + 104 + 2 * s'.msgDepth)
    (hPos : r' rPos = s'.pos) (hDep : r' rDepth = s'.curEnd)
    (hMode : r' rMode = encMT (hp + 400 + 3 * topEnd) s')
    (hAcc : r' rAcc = encCtx (hp + 400 + 3 * topEnd) s')
    (hSh : r' rShift = s'.shift)
    (hVn : ∀ k, 1 ≤ k → k ≤ 8 → m' (hp + k) = s'.slots k)
    (hCh : ∀ k, 10 ≤ k → k ≤ 67 → m' (hp + k) = s'.slots k)
    (hAccS : m' (hp + 9) = s'.acc)
    (hErrS : m' (hp + 112) = s'.err)
    (hSaved : s'.grpDepth ≠ 0 →
      m' (hp + 113) = (hp + 400 + 3 * topEnd) + 128 * rowOf s'.ctx (s'.slots 81))
    (hLink : m' (hp + 116) = hp + 12 * s'.curLinkIdx)
    (hMsg : MsgStkMem m' hp (hp + 400 + 3 * topEnd) (s'.slots 81) s'.msgStk)
    (hGrp : ∀ j, 1 ≤ j → j ≤ s'.grpDepth →
      m' (hp + 152 + j) = ((s'.grpStk.getD (s'.grpDepth - j) 0) <<< 3) ||| 4)
    (hV1 : SpqrV1MemRel m' hp (r' regFp) s') :
    SpqrCoreInv w fp hp x topEnd q0 m0 s' q' r' m' where
  queries_eq := hq.trans hc.queries_eq
  reg_hp     := hHp
  hp_dyn_lo  := hFpLo
  hp_dyn_hi  := hFpHi
  reg_w      := hW
  reg_mask   := hMask
  reg_end    := hEnd
  reg_pos    := hPos
  reg_depth  := hDep
  reg_mode   := hMode
  reg_acc    := hAcc
  reg_shift  := hSh
  mem_low    := fun a ha => (hag a (fun hm => absurd (hMod_hi a hm) (by omega))).trans (hc.mem_low a ha)
  vn_slots   := hVn
  ch_slots   := hCh
  acc_slot   := hAccS
  err_slot   := hErrS
  saved_ctx  := hSaved
  top_slot   := (hag _ (fun hm => (hMod_fixed _ hm).1 rfl)).trans hc.top_slot
  fp_slot    := (hag _ (fun hm => (hMod_fixed _ hm).2.1 rfl)).trans hc.fp_slot
  link_slot  := hLink
  x1_slot    := (hag _ (fun hm => (hMod_fixed _ hm).2.2 rfl)).trans hc.x1_slot
  msg_stk    := hMsg
  grp_stk    := hGrp
  v1_rel     := hV1
  tbl_rel    := KeyTableAt_of_agree hc.tbl_rel (fun a ha => hag a (fun hm => hMod_tbl a hm ha))

end Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesSpqrCore
