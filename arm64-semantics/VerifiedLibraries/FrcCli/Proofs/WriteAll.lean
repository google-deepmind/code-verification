/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.FrcCli.Proofs.ReadWrite

/-!
# `frc_write_all` Proof (`VerifiedLibraries.FrcCli.Proofs.WriteAll`)

Verifies `frc_write_allAtom` (`0x5c` bytes, `stackNeed = 48 + stdio.writeStackNeed`) writing
`bs` (`bs.length < 2 ^ 63`) to `STDOUT_FILENO` (`fd = 1`) via `FrcStdioIface`:
- When `bs = []`, `cbz x19, +0x44` exits immediately without dereferencing `buf` (`rb.x0` may even
  be `0#64`), returning `0#64` and leaving `stdoutStream outBytes` unchanged (`outBytes ++ []`).
- When `bs ≠ []`, `bl write(1, buf, len)` writes `n = min rem.length MAX_RW_COUNT` bytes per
  iteration (`1 ≤ n ≤ rem.length < 2 ^ 63`), advancing `buf += n` and `len -= n` via `b.gt +0x18`
  until `rem = []` (`cbz x19, +0x44`), returning `0#64` with `stdoutStream (outBytes ++ bs)`.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open Carbon
open Carbon.ObjLink

/-- Conditional read-buffer ownership for `frc_write_all`: `emp` when `bs = []` (allowing
    `buf = 0#64`), and `ptsTo ptr dq bs` when `bs ≠ []`. -/
def frcWriteBuf (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  match bs with
  | [] => emp
  | _ :: _ => ptsTo ptr dq bs

/-- AAPCS64 contract for `frc_write_all(buf, len)` (`stackNeed = 48 + sWrite`). -/
def frcWriteAllSpec (dq : Dfrac) (bs outBytes : List (BitVec 8)) (sWrite : Nat) : AbiSpec where
  stackNeed := 48 + sWrite
  pre := fun rb =>
    ⌜rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 63 ∧
      (bs ≠ [] → rb.x0.toNat + bs.length ≤ 2 ^ 64)⌝ ∗
    stdoutStream outBytes ∗
    frcWriteBuf rb.x0 dq bs
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    stdoutStream (outBytes ++ bs) ∗
    frcWriteBuf rb.x0 dq bs

theorem frcWriteAllSpec_frameX16 (dq : Dfrac) (bs outBytes : List (BitVec 8)) (sWrite : Nat) :
    (frcWriteAllSpec dq bs outBytes sWrite).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem frcWriteAllSpec_frameX30 (dq : Dfrac) (bs outBytes : List (BitVec 8)) (sWrite : Nat) :
    (frcWriteAllSpec dq bs outBytes sWrite).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem sp_sub48_aligned16 {sp : BitVec 64}
    (hal : sp.toNat % 16 = 0) (hle : 48 ≤ sp.toNat) :
    (sp - 0x30#64).toNat % 16 = 0 := by
  have h48 : (0x30#64 : BitVec 64).toNat = 48 := by decide
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h48]; exact hle)), h48]
  omega

private theorem slt_zero_ofNat_pos {n : Nat} (hpos : 0 < n) (hn63 : n < 2 ^ 63) :
    BitVec.slt 0#64 (BitVec.ofNat 64 n) = true := by
  have hn64 : n < 2 ^ 64 := by omega
  rw [BitVec.slt_eq_decide]
  apply decide_eq_true
  have htoInt0 : (0#64 : BitVec 64).toInt = 0 := rfl
  have htoIntN : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
    have hmul : ¬ (2 * n ≥ 2 ^ 64) := by omega
    simp [hmul]
  rw [htoInt0, htoIntN]
  omega

private theorem ofNat64_ne_zero_of_pos {n : Nat} (hpos : 0 < n) (hn63 : n < 2 ^ 63) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at hnat
  omega

private theorem lt_syscallErrThreshold_of_lt_pow63 {n : Nat} (hn63 : n < 2 ^ 63) :
    BitVec.ofNat 64 n < VerifiedLibraries.MuslRust.syscallErrThreshold := by
  have hthr : VerifiedLibraries.MuslRust.syscallErrThreshold.toNat = 2 ^ 64 - 4095 := by decide
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

private theorem sub_ofNat64_eq {len n : Nat} (hle : n ≤ len) (hlen : len < 2 ^ 63) :
    BitVec.ofNat 64 len - BitVec.ofNat 64 n = BitVec.ofNat 64 (len - n) := by
  have hl64 : len < 2 ^ 64 := by omega
  have hn64 : n < 2 ^ 64 := by omega
  have hd64 : len - n < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hl64, Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt hd64]
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hl64, Nat.mod_eq_of_lt hn64]
  omega

private theorem min_maxRwCount_bounds {len : Nat} (hpos : 0 < len) (hlen : len < 2 ^ 63) :
    0 < min len MAX_RW_COUNT ∧
    min len MAX_RW_COUNT ≤ len ∧
    min len MAX_RW_COUNT < 2 ^ 63 ∧
    len - min len MAX_RW_COUNT < len := by
  have hmax : 0 < MAX_RW_COUNT := by decide
  have hpos_m : 0 < min len MAX_RW_COUNT := Nat.lt_min.mpr ⟨hpos, hmax⟩
  have hle_m : min len MAX_RW_COUNT ≤ len := Nat.min_le_left _ _
  exact ⟨hpos_m, hle_m, Nat.lt_of_le_of_lt hle_m hlen, Nat.sub_lt hpos hpos_m⟩

private theorem frcWriteBuf_eq_ptsTo (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    frcWriteBuf ptr dq bs = ptsTo ptr dq bs := by
  cases bs with
  | nil => exact (ptsTo_nil ptr dq).symm
  | cons _ _ => rfl

private theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h

private def writeAllCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (stdio : FrcStdioIface onExit pl) : SepProp :=
  CodeAtomLoaded frc_write_allAtom pl ∗ stdio.Ctx

private instance instSepPersistentWriteAllCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (stdio : FrcStdioIface onExit pl) : SepPersistent (writeAllCtx stdio) := by
  unfold writeAllCtx
  infer_instance

private structure WriteAllFramePreserved (rb0 rb : MachineRegs) : Prop where
  x22_eq : rb.x22 = rb0.x22
  x23_eq : rb.x23 = rb0.x23
  x24_eq : rb.x24 = rb0.x24
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  x29_eq : rb.x29 = rb0.sp - 0x30#64
  sp_eq  : rb.sp = rb0.sp - 0x30#64
  d8_eq  : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq  : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem frame_after_sym_call {rb0 rb_base rb_call rb_ret rb_cur : MachineRegs}
    (hf : WriteAllFramePreserved rb0 rb_base) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (h22 : rb_cur.x22 = rb_base.x22 := by rfl) (h23 : rb_cur.x23 = rb_base.x23 := by rfl)
    (h24 : rb_cur.x24 = rb_base.x24 := by rfl) (h25 : rb_cur.x25 = rb_base.x25 := by rfl)
    (h26 : rb_cur.x26 = rb_base.x26 := by rfl) (h27 : rb_cur.x27 = rb_base.x27 := by rfl)
    (h28 : rb_cur.x28 = rb_base.x28 := by rfl) (h29 : rb_cur.x29 = rb_base.x29 := by rfl)
    (hsp : rb_cur.sp = rb_base.sp := by rfl)
    (hsimd : rb_cur.simd = rb_ret.simd := by rfl)
    (hsimd_call : rb_call.simd = rb_base.simd := by rfl) :
    WriteAllFramePreserved rb0 rb_cur :=
  ⟨h22.trans hf.x22_eq, h23.trans hf.x23_eq, h24.trans hf.x24_eq, h25.trans hf.x25_eq,
   h26.trans hf.x26_eq, h27.trans hf.x27_eq, h28.trans hf.x28_eq, h29.trans hf.x29_eq,
   hsp.trans hf.sp_eq,
   ((congrArg (fun s => s.v8.truncate 64) hsimd).trans
     (hcs.d8_eq.trans (congrArg (fun s => s.v8.truncate 64) hsimd_call))).trans hf.d8_eq,
   ((congrArg (fun s => s.v9.truncate 64) hsimd).trans
     (hcs.d9_eq.trans (congrArg (fun s => s.v9.truncate 64) hsimd_call))).trans hf.d9_eq,
   ((congrArg (fun s => s.v10.truncate 64) hsimd).trans
     (hcs.d10_eq.trans (congrArg (fun s => s.v10.truncate 64) hsimd_call))).trans hf.d10_eq,
   ((congrArg (fun s => s.v11.truncate 64) hsimd).trans
     (hcs.d11_eq.trans (congrArg (fun s => s.v11.truncate 64) hsimd_call))).trans hf.d11_eq,
   ((congrArg (fun s => s.v12.truncate 64) hsimd).trans
     (hcs.d12_eq.trans (congrArg (fun s => s.v12.truncate 64) hsimd_call))).trans hf.d12_eq,
   ((congrArg (fun s => s.v13.truncate 64) hsimd).trans
     (hcs.d13_eq.trans (congrArg (fun s => s.v13.truncate 64) hsimd_call))).trans hf.d13_eq,
   ((congrArg (fun s => s.v14.truncate 64) hsimd).trans
     (hcs.d14_eq.trans (congrArg (fun s => s.v14.truncate 64) hsimd_call))).trans hf.d14_eq,
   ((congrArg (fun s => s.v15.truncate 64) hsimd).trans
     (hcs.d15_eq.trans (congrArg (fun s => s.v15.truncate 64) hsimd_call))).trans hf.d15_eq⟩

/-- One iteration of the `frc_write_all` loop at `+0x18` given induction hypothesis `hrec` for
    strictly smaller `rem'`. -/
private theorem writeAll_iter_at_0x18
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (stdio : FrcStdioIface onExit pl) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hven : pl.veneerAt frc_write_allAtom.id 0x2c = none)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 48 ≤ rb0.sp.toNat)
    (hlen_bs : bs.length < 2 ^ 63)
    (acc rem : List (BitVec 8)) (rb : MachineRegs)
    (hsplit : acc ++ rem = bs)
    (hf : WriteAllFramePreserved rb0 rb)
    (hx19 : rb.x19 = BitVec.ofNat 64 rem.length)
    (hx20 : rb.x20 = rb0.x0 + BitVec.ofNat 64 acc.length)
    (hrec : ∀ (acc' rem' : List (BitVec 8)) (rb_next : MachineRegs),
      rem'.length < rem.length →
      acc' ++ rem' = bs →
      WriteAllFramePreserved rb0 rb_next →
      rb_next.x19 = BitVec.ofNat 64 rem'.length →
      rb_next.x20 = rb0.x0 + BitVec.ofNat 64 acc'.length →
      let sp' := rb0.sp - 0x30#64
      Reaches onExit (pl.atomAddr frc_write_allAtom.id + 0x18#64)
        (writeAllCtx stdio ∗ regsOwn rb_next ∗ StackBelow sp' stdio.writeStackNeed ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x21) ∗
          ptsToUninit (sp' + 0x18#64) 8 ∗
          ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          stdoutStream (outBytes ++ acc') ∗
          ptsTo rb0.x0 dq acc' ∗
          ptsTo (rb0.x0 + BitVec.ofNat 64 acc'.length) dq rem')
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (48 + stdio.writeStackNeed) ∗
          (frcWriteAllSpec dq bs outBytes stdio.writeStackNeed).post rb0 rb')) :
    let sp' := rb0.sp - 0x30#64
    Reaches onExit (pl.atomAddr frc_write_allAtom.id + 0x18#64)
      (writeAllCtx stdio ∗ regsOwn rb ∗ StackBelow sp' stdio.writeStackNeed ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x21) ∗
        ptsToUninit (sp' + 0x18#64) 8 ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        stdoutStream (outBytes ++ acc) ∗
        ptsTo rb0.x0 dq acc ∗
        ptsTo (rb0.x0 + BitVec.ofNat 64 acc.length) dq rem)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (48 + stdio.writeStackNeed) ∗
        (frcWriteAllSpec dq bs outBytes stdio.writeStackNeed).post rb0 rb') := by
  intro sp'
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp_bound
  have hcode : writeAllCtx stdio ⊢ CodeAtomLoaded frc_write_allAtom pl := sepConj_elim_left _ _
  let rb1 : MachineRegs :=
    { rb with
      x19 := BitVec.ofNat 64 rem.length, x20 := rb0.x0 + BitVec.ofNat 64 acc.length,
      x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25,
      x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
      x29 := sp', sp := sp' }
  have hrb : rb = rb1 := by
    rw [Carbon.MachineRegs.eta_eq rb, hx19, hx20,
      hf.x22_eq, hf.x23_eq, hf.x24_eq, hf.x25_eq,
      hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.x29_eq, hf.sp_eq]
  have hf' : WriteAllFramePreserved rb0 rb1 := hrb ▸ hf
  rw [hrb]
  dsimp only [rb1]
  cases rem with
  | nil =>
    have hacc : acc = bs := by simpa using hsplit
    subst hacc
    simp only [List.length_nil, ptsTo_nil]
    have h0 : BitVec.ofNat 64 0 = 0#64 := rfl
    rw [h0]
    dsimp only [frcWriteAllSpec]
    rw [frcWriteBuf_eq_ptsTo]
    sym_steps 7
    simp only [sp', BitVec.sub_add_cancel]
    sym_stack_free
    have hd8 : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 := hf.d8_eq
    have hd9 : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 := hf.d9_eq
    have hd10 : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := hf.d10_eq
    have hd11 : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := hf.d11_eq
    have hd12 : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := hf.d12_eq
    have hd13 : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := hf.d13_eq
    have hd14 : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := hf.d14_eq
    have hd15 : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := hf.d15_eq
    sym_ret
  | cons b bs' =>
    have hlen_split : acc.length + (b :: bs').length = bs.length := by
      rw [← List.length_append, hsplit]
    have hpos : 0 < bs'.length + 1 := by omega
    have hlt' : bs'.length + 1 < 2 ^ 63 := by
      simp only [List.length_cons] at hlen_split; omega
    have hnz : (BitVec.ofNat 64 (bs'.length + 1) == 0#64) = false :=
      ofNat64_ne_zero_of_pos hpos hlt'
    have hthr : BitVec.ofNat 64 (bs'.length + 1) < VerifiedLibraries.MuslRust.syscallErrThreshold :=
      lt_syscallErrThreshold_of_lt_pow63 hlt'
    have hlen_toNat : (BitVec.ofNat 64 (bs'.length + 1)).toNat = (b :: bs').length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs'.length + 1 < 2 ^ 64)]
      simp [List.length_cons]
    sym_branch hz
    · sym_steps 4
      have hwrite :
          AbiCallOk onExit (pl.symAddr "write") (writeAllCtx stdio)
            (frcStdoutWriteSpec dq (b :: bs') (outBytes ++ acc) stdio.writeStackNeed) :=
        AbiCallOk.mono_ctx (by unfold writeAllCtx; sep_cancel)
          (stdio.write_ok dq (b :: bs') (outBytes ++ acc))
      sym_call hwrite
      let n := min (b :: bs').length MAX_RW_COUNT
      let chunk := (b :: bs').take n
      let rem' := (b :: bs').drop n
      apply Reaches.assert_pure
        (φ := rb_ret.x0 = BitVec.ofNat 64 n)
        (by sep_cancel)
      intro hx0_w
      rw [hx0_w]
      obtain ⟨hn_pos, hn_le, hn_lt63, hsub_lt⟩ := min_maxRwCount_bounds hpos hlt'
      have hchunk_len : chunk.length = n := by
        dsimp only [chunk]; exact List.length_take_of_le hn_le
      have hrem'_len : rem'.length = (b :: bs').length - n := by
        dsimp only [rem']; exact List.length_drop
      have hrem'_lt : rem'.length < (b :: bs').length := by
        rw [hrem'_len]; exact hsub_lt
      have hsplit_next : (acc ++ chunk) ++ rem' = bs := by
        dsimp only [chunk, rem']
        rw [List.append_assoc, List.take_append_drop]
        exact hsplit
      have hx19_sub :
          BitVec.ofNat 64 (b :: bs').length - BitVec.ofNat 64 n =
          BitVec.ofNat 64 rem'.length := by
        rw [hrem'_len]
        exact sub_ofNat64_eq hn_le hlt'
      have hpts_rebalance :
          (ptsTo rb0.x0 dq acc ∗
            ptsTo (rb0.x0 + BitVec.ofNat 64 acc.length) dq (b :: bs')) =
          (ptsTo rb0.x0 dq (acc ++ chunk) ∗
            ptsTo (rb0.x0 + BitVec.ofNat 64 (acc ++ chunk).length) dq rem') := by
        have h1 : acc.length + (b :: bs').length ≤ 2 ^ 64 := by omega
        have h2 : (acc ++ chunk).length + rem'.length ≤ 2 ^ 64 := by
          rw [← List.length_append, hsplit_next]; omega
        calc
          (ptsTo rb0.x0 dq acc ∗ ptsTo (rb0.x0 + BitVec.ofNat 64 acc.length) dq (b :: bs'))
              = ptsTo rb0.x0 dq (acc ++ (b :: bs')) :=
            (ptsTo_append (addr := rb0.x0) (dq := dq) (bs1 := acc) (bs2 := b :: bs') h1).symm
          _ = ptsTo rb0.x0 dq ((acc ++ chunk) ++ rem') := by
            rw [hsplit, hsplit_next]
          _ = (ptsTo rb0.x0 dq (acc ++ chunk) ∗
                ptsTo (rb0.x0 + BitVec.ofNat 64 (acc ++ chunk).length) dq rem') :=
            ptsTo_append (addr := rb0.x0) (dq := dq) (bs1 := acc ++ chunk) (bs2 := rem') h2
      sym_steps 3
      sym_branch hgt
      · apply with_cur_regs; intro rb_next
        have hf_next : WriteAllFramePreserved rb0 rb_next :=
          frame_after_sym_call hf' hcs
        have hx19_next : rb_next.x19 = BitVec.ofNat 64 rem'.length := hx19_sub
        have hx20_next : rb_next.x20 = rb0.x0 + BitVec.ofNat 64 (acc ++ chunk).length := by
          dsimp only [rb_next]
          rw [List.length_append, hchunk_len]
        refine Reaches.mono_pre ?_
          (hrec (acc ++ chunk) rem' rb_next hrem'_lt hsplit_next hf_next hx19_next hx20_next)
        change _ ⊢
          (writeAllCtx stdio ∗ regsOwn rb_next ∗ StackBelow sp' stdio.writeStackNeed ∗
            ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x21) ∗
            ptsToUninit (sp' + 0x18#64) 8 ∗
            ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            stdoutStream (outBytes ++ (acc ++ chunk)) ∗
            ptsTo rb0.x0 dq (acc ++ chunk) ∗
            ptsTo (rb0.x0 + BitVec.ofNat 64 (acc ++ chunk).length) dq rem')
        rw [← hpts_rebalance, ← List.append_assoc outBytes acc chunk]
        dsimp only [chunk, n]
        sep_cancel
      · have hslt : BitVec.slt 0#64 (BitVec.ofNat 64 n) = true :=
          slt_zero_ofNat_pos hn_pos hn_lt63
        simp [hslt] at hgt

/-- `frc_write_all` loop at `+0x18` by strong induction on `rem.length` (`rem.length ≤ fuel`). -/
private theorem writeAll_loop_at_0x18
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (stdio : FrcStdioIface onExit pl) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hven : pl.veneerAt frc_write_allAtom.id 0x2c = none)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 48 ≤ rb0.sp.toNat)
    (hlen_bs : bs.length < 2 ^ 63) :
    ∀ (fuel : Nat) (acc rem : List (BitVec 8)) (rb : MachineRegs),
      rem.length ≤ fuel →
      acc ++ rem = bs →
      WriteAllFramePreserved rb0 rb →
      rb.x19 = BitVec.ofNat 64 rem.length →
      rb.x20 = rb0.x0 + BitVec.ofNat 64 acc.length →
      let sp' := rb0.sp - 0x30#64
      Reaches onExit (pl.atomAddr frc_write_allAtom.id + 0x18#64)
        (writeAllCtx stdio ∗ regsOwn rb ∗ StackBelow sp' stdio.writeStackNeed ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x21) ∗
          ptsToUninit (sp' + 0x18#64) 8 ∗
          ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          stdoutStream (outBytes ++ acc) ∗
          ptsTo rb0.x0 dq acc ∗
          ptsTo (rb0.x0 + BitVec.ofNat 64 acc.length) dq rem)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (48 + stdio.writeStackNeed) ∗
          (frcWriteAllSpec dq bs outBytes stdio.writeStackNeed).post rb0 rb') := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc rem rb hfuel hsplit hf hx19 hx20
    exact writeAll_iter_at_0x18 stdio dq bs outBytes hven rb0 hsp0 hsp_bound hlen_bs
      acc rem rb hsplit hf hx19 hx20
      (fun _ _ _ hlt => absurd hlt (by omega))
  | succ fuel' ih =>
    intro acc rem rb hfuel hsplit hf hx19 hx20
    exact writeAll_iter_at_0x18 stdio dq bs outBytes hven rb0 hsp0 hsp_bound hlen_bs
      acc rem rb hsplit hf hx19 hx20
      (fun acc' rem' rb_next hlt => ih acc' rem' rb_next (by omega))

/-- `frc_write_allAtom` satisfies `frcWriteAllSpec` (`stackNeed = 48 + stdio.writeStackNeed`). -/
theorem frc_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (stdio : FrcStdioIface onExit pl) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hven : pl.veneerAt frc_write_allAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr frc_write_allAtom.id)
      (CodeAtomLoaded frc_write_allAtom pl ∗ stdio.Ctx)
      (frcWriteAllSpec dq bs outBytes stdio.writeStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcWriteAllSpec]
  change Reaches onExit _ (writeAllCtx stdio ∗ _) _
  apply Reaches.assert_pure
    (φ := rb0.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 63 ∧
      (bs ≠ [] → rb0.x0.toNat + bs.length ≤ 2 ^ 64))
    (by sep_cancel)
  rintro ⟨hx1, hlt, _hbnd⟩
  have hcode : writeAllCtx stdio ⊢ CodeAtomLoaded frc_write_allAtom pl := sepConj_elim_left _ _
  sym_stack_alloc 48
  have hsp_al : (rb0.sp - 0x30#64).toNat % 16 = 0 :=
    sp_sub48_aligned16 hsp0 hsp_bound
  sym_steps 6
  apply with_cur_regs; intro rb_18
  have hf_18 : WriteAllFramePreserved rb0 rb_18 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx19_0 : rb_18.x19 = BitVec.ofNat 64 bs.length := hx1
  have hx20_0 : rb_18.x20 = rb0.x0 + BitVec.ofNat 64 ([] : List (BitVec 8)).length :=
    (BitVec.add_zero rb0.x0).symm
  have hpts_nil : ptsTo rb0.x0 dq ([] : List (BitVec 8)) = emp := ptsTo_nil rb0.x0 dq
  have hadd0 : rb0.x0 + BitVec.ofNat 64 ([] : List (BitVec 8)).length = rb0.x0 :=
    BitVec.add_zero rb0.x0
  have hstack_sub : 48 + stdio.writeStackNeed - 48 = stdio.writeStackNeed :=
    Nat.add_sub_cancel_left 48 stdio.writeStackNeed
  have hsp_off24 : rb0.sp - 48#64 + 16#64 + 8#64 = rb0.sp - 48#64 + 24#64 := by
    rw [BitVec.add_assoc (rb0.sp - 48#64) 16#64 8#64]
    rfl
  refine Reaches.mono_pre ?_
    (writeAll_loop_at_0x18 stdio dq bs outBytes hven rb0 hsp0 hsp_bound hlt
      bs.length [] bs rb_18 (Nat.le_refl _) (List.nil_append bs) hf_18 hx19_0 hx20_0)
  rw [hpts_nil, hadd0, List.append_nil, hstack_sub, hsp_off24, frcWriteBuf_eq_ptsTo]
  sep_cancel

end VerifiedLibraries.FrcCli

end
