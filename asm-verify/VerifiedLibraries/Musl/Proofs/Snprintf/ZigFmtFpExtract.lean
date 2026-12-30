/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEnv
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpModel
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.F128Exact

import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpExtract
import VerifiedLibraries.Musl.Proofs.F128.Specs
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import ProofLib.Arm64.V5.Arm64RawStep

/-!
# Decimal `r_off` Init & Base-$10^9$ Limb Extraction Loop for Zig/Musl `fmt_fp`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpExtract`)

Verifies Phase 2 (`bFloatExtract = 167` → `bFloatExtractLoop = 168` → `bFloatAfterExtract = 169`)
of `fmt_fp` inlined inside `printf_core` (`zigPrintfCoreAtom`) on ProofLib V5 `MidProg`
(`CoreFpWpBlk`):
- `bFloatExtract` (`0x0a68`): chooses `r_off = (e2 < 0 ? 0 : 6912)` (`rIdx = 0` or `1728`) and
  initializes `a = r = z = big + r_off`.
- `bFloatExtractLoop` (`0x0a80`): executes `do { *z++ = (uint32_t)y; y = 1e9 * (y - q); } while (y)`
  via `__fixunstfsi`, `__floatsitf`, `__floatunsitf`, `__subtf3`, `__multf3` (discharging
  `Multf3CarryOk` via `multf3CarryOk_of_lo32_zero_left` on `1e9`), and `__netf2`, terminating in
  `1..11` iterations with exact `BigBufOwn` matching `fmtFpExtractAux`.
- `core_fp_extract_ok` & `core_fp_extract_of_finite_ok`: hand off to the scaling continuation at
  `bFloatAfterExtract` (`0x0ad8`) with `BigBufOwn`, `LimbsLtBase`, `1 ≤ limbs.length ≤ 11`, and
  both 16-byte scratch slots (`ab 0 + 112`, `ab 0 + 288`) restored to `ptsToUninit`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Pure.FmtFp
open VerifiedLibraries.Musl.F128
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

/-! ## 1. Exact Entry Argument Lists (`b167`, `b168`, `b169`) -/

/-- Exact 9-value entry argument list for `bFloatExtract` (`b167`, `0x0a68`),
    matching `entryLocs = [x21, x23, x25, x29, v8, x19, x22, x26, v0]`. -/
@[expose] public def coreFpExtractArgs
    (x21 x23 x25 fp : BitVec 64) (v8 : BitVec 128)
    (e2Reg x22 x26 : BitVec 64) (yScaled : BitVec 128) : List Val :=
  [Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25, Val.int .w64 fp,
   Val.v128 v8, Val.int .w64 e2Reg, Val.int .w64 x22, Val.int .w64 x26,
   Val.v128 yScaled]

/-- Exact 12-value entry argument list for `bFloatExtractLoop` (`b168`, `0x0a80`),
    matching `entryLocs = [x21, x23, x25, x27, x29, v8, x19, x28, x22, x26, x24, v0]`. -/
private def coreFpExtractLoopArgs (ab : AllocaId → BitVec 64)
    (x21 x23 x25 fp : BitVec 64) (v8 : BitVec 128)
    (e2Reg x22 x26 : BitVec 64) (rIdx zIdx : Nat) (yCur : BitVec 128) : List Val :=
  [Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
   Val.int .w64 (BitVec.ofNat 64 (4 * rIdx)), Val.int .w64 fp,
   Val.v128 v8, Val.int .w64 e2Reg,
   Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
   Val.int .w64 x22, Val.int .w64 x26,
   Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
   Val.v128 yCur]

/-- Exact 11-value entry argument list for `bFloatAfterExtract` (`b169`, `0x0ad8`),
    matching `entryLocs = [x21, x23, x25, x27, x29, v8, x19, x28, x22, x26, x24]`. -/
@[expose] public def coreFpExtractExitArgs (ab : AllocaId → BitVec 64)
    (x21 x23 x25 fp : BitVec 64) (v8 : BitVec 128)
    (e2Reg x22 x26 : BitVec 64) (rIdx zIdx : Nat) : List Val :=
  [Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
   Val.int .w64 (BitVec.ofNat 64 (4 * rIdx)), Val.int .w64 fp,
   Val.v128 v8, Val.int .w64 e2Reg,
   Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
   Val.int .w64 x22, Val.int .w64 x26,
   Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx))]

/-! ## 2. `bupd` Absorption & Scratch Buffer Helpers -/

/-- `bFloatExtractLoop` (`b168`) starts with `allocaAddr 0 288; store .w128`, so it absorbs `|==>`. -/
private theorem coreFpWpBlk_bFloatExtractLoop_bupd
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {args : List Val} :
    |==> CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtractLoop args ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtractLoop args :=
  wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) (fuel := 1) (by decide +kernel)

/-- `bFloatAfterExtract` (`b169`) executes `store .w64 (ab 0 + 56) r_off`, so it absorbs `|==>`. -/
public theorem coreFpWpBlk_bFloatAfterExtract_bupd
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {args : List Val} :
    |==> CoreFpWpBlk onExit symAddr sc vc ab post bFloatAfterExtract args ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatAfterExtract args :=
  wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) (fuel := 1) (by decide +kernel)

/-- `bFloatExtract` (`b167`) branches unconditionally to `bFloatExtractLoop`, so it absorbs `|==>`. -/
public theorem coreFpWpBlk_bFloatExtract_bupd
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {args : List Val} :
    |==> CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtract args ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtract args :=
  wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) (fuel := 2) (by decide +kernel)

private theorem ptsToU128_to_uninit (addr : BitVec 64) (v : BitVec 128) :
    ptsToU128 addr .full v ⊢ |==> ptsToUninit addr 16 :=
  AtomSep.stackFrame_ptsTo_to_uninit_len (by simp [leBytes128])

/-- Uniform extraction buffer state: uninitialized `big[1844]` before iteration 0 (`acc = []`),
    and `BigBufOwn bigBase rIdx rIdx (rIdx + acc.length) acc` after one or more limbs are stored. -/
private def ExtractBuf (bigBase : BitVec 64) (rIdx : Nat) (acc : List (BitVec 32)) : SepProp :=
  if acc.isEmpty then ptsToUninit bigBase 7376
  else BigBufOwn bigBase rIdx rIdx (rIdx + acc.length) acc

private theorem extractBuf_nil (bigBase : BitVec 64) (rIdx : Nat) :
    ExtractBuf bigBase rIdx [] = ptsToUninit bigBase 7376 := rfl

private theorem extractBuf_cons (bigBase : BitVec 64) (rIdx : Nat) (w : BitVec 32)
    (ws : List (BitVec 32)) :
    ExtractBuf bigBase rIdx (w :: ws) =
      BigBufOwn bigBase rIdx rIdx (rIdx + (w :: ws).length) (w :: ws) := rfl

private theorem extractBuf_snoc (bigBase : BitVec 64) (rIdx : Nat)
    (acc : List (BitVec 32)) (w : BitVec 32) :
    ExtractBuf bigBase rIdx (acc ++ [w]) =
      BigBufOwn bigBase rIdx rIdx (rIdx + (acc ++ [w]).length) (acc ++ [w]) := by
  cases acc <;> rfl

private theorem extractBuf_push_back (bigBase : BitVec 64) (rIdx : Nat)
    (acc : List (BitVec 32)) (hLt : rIdx + acc.length < 1844) :
    ExtractBuf bigBase rIdx acc ⊢
      ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (rIdx + acc.length))) 4 ∗
      (∀ₛ w : BitVec 32,
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (rIdx + acc.length))) .full w -∗
        BigBufOwn bigBase rIdx rIdx (rIdx + (acc ++ [w]).length) (acc ++ [w])) := by
  cases acc with
  | nil =>
    simp only [extractBuf_nil, List.length_nil, Nat.add_zero, List.nil_append, List.length_singleton]
    refine Entails.trans (bigBufOwn_init_split bigBase rIdx hLt) ?_
    refine Entails.trans (by sep_perm :
        ptsToUninit bigBase (4 * rIdx) ∗
        ptsToUninit (bigBase + BitVec.ofNat 64 (4 * rIdx)) 4 ∗
        ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (rIdx + 1))) (4 * (1844 - (rIdx + 1))) ⊢
        ptsToUninit (bigBase + BitVec.ofNat 64 (4 * rIdx)) 4 ∗
        (ptsToUninit bigBase (4 * rIdx) ∗
         ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (rIdx + 1))) (4 * (1844 - (rIdx + 1))))) ?_
    refine sepConj_mono (Entails.refl _) (sepForall_intro fun w => sepImp_intro ?_)
    exact Entails.trans (by sep_perm) (bigBufOwn_init bigBase rIdx w hLt)
  | cons hd tl =>
    rw [extractBuf_cons]
    have hNe : rIdx < rIdx + (hd :: tl).length := by simp
    have hPush := bigBufOwn_push_back_ne bigBase rIdx rIdx (rIdx + (hd :: tl).length)
      (hd :: tl) hNe hLt
    simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using hPush

/-! ## 3. Pure `binary128` Arithmetic & `fmtFpExtractAux` Bridges -/

private theorem f128OfInt32_oneBillion :
    f128OfInt32 1000000000#32 = f128OneBillion := by decide

private theorem f128OneBillion_eq_mkNorm :
    f128OneBillion = mkNormF128 (5 ^ 9) 9 := by decide

private theorem f128OneBillion_lo32 :
    f128OneBillion.extractLsb' 0 32 = 0#32 := by decide

private theorem multf3CarryOk_oneBillion (b : BitVec 128) :
    Multf3CarryOk f128OneBillion b :=
  multf3CarryOk_of_lo32_zero_left f128OneBillion b f128OneBillion_lo32

private theorem f128ResultEq_eq_of_not_nan {expected actual : BitVec 128}
    (hNotNaN : VerifiedLibraries.Musl.Pure.f128IsNaN expected = false)
    (hEq : F128ResultEq expected actual) : actual = expected := by
  unfold F128ResultEq at hEq
  simp only [hNotNaN, Bool.false_eq_true, ↓reduceIte] at hEq
  exact hEq

private theorem f128IsNaN_mkNormF128 (m : Nat) (e : Int) (hm_lt : m < 2 ^ 113)
    (he_lo : m ≠ 0 → -16382 ≤ e + Int.ofNat (Nat.log2 m))
    (he_hi : m ≠ 0 → e + Int.ofNat (Nat.log2 m) ≤ 16383) :
    VerifiedLibraries.Musl.Pure.f128IsNaN (mkNormF128 m e) = false := by
  rw [← FmtFp.f128IsNaN_eq_pure]
  by_cases hm : m = 0
  · subst hm; simp [mkNormF128]; decide
  · have hf := mkNormF128_fields m e (Nat.pos_of_ne_zero hm) hm_lt (he_lo hm) (he_hi hm)
    rcases hf with ⟨_, hExp, _, _, hExpLt, _, _, _⟩
    unfold FmtFp.f128IsNaN
    have hNe : FmtFp.f128Exp (mkNormF128 m e) ≠ 0x7fff#15 := fun h => by
      have h0 := congrArg BitVec.toNat h
      rw [hExp] at h0; simp only [Int.ofNat_eq_natCast] at hExpLt h0; simp at h0; omega
    simp [beq_false_of_ne hNe]

private theorem f128IsNaN_f128OfUInt32 (q : BitVec 32) :
    FmtFp.f128IsNaN (FmtFp.f128OfUInt32 q) = false := by
  rw [FmtFp.f128OfUInt32_eq_mkNormF128, FmtFp.f128IsNaN_eq_pure]
  have hlt32 : q.toNat < 2 ^ 32 := q.isLt
  have hlt113 : q.toNat < 2 ^ 113 := Nat.lt_trans hlt32 (by decide)
  exact f128IsNaN_mkNormF128 q.toNat 0 hlt113
    (fun _ => by simp only [Int.ofNat_eq_natCast]; omega)
    (fun hnz => by
      have hlog := log2_le_of_lt_pow2 hnz hlt32
      simp only [Int.ofNat_eq_natCast]; omega)

private theorem f128Mul_oneBillion_comm_mkNormF128 (r s : Nat)
    (hr_lt : r < 2 ^ 113) (hr5_lt : r * 5 ^ 9 < 2 ^ 113) (hs_le : s ≤ 84) :
    VerifiedLibraries.Musl.Pure.f128Mul f128OneBillion (mkNormF128 r (-Int.ofNat s)) =
      mkNormF128 (r * 5 ^ 9) (-Int.ofNat s + 9) := by
  rw [← f128MulSpecFn_eq_pure, f128OneBillion_eq_mkNorm]
  have h5r_lt : 5 ^ 9 * r < 2 ^ 113 := by rw [Nat.mul_comm]; exact hr5_lt
  have hMul := f128MulSpecFn_exact (5 ^ 9) r 9 (-Int.ofNat s)
    (by decide) hr_lt h5r_lt
    (fun _ => by decide) (fun _ => by decide)
    (fun _ => by simp only [Int.ofNat_eq_natCast]; omega)
    (fun hnz => by
      have hlog := log2_le_of_lt_pow2 hnz hr_lt
      simp only [Int.ofNat_eq_natCast]; omega)
    (fun _ => by simp only [Int.ofNat_eq_natCast]; omega)
    (fun hnz => by
      have hlog := log2_le_of_lt_pow2 hnz h5r_lt
      simp only [Int.ofNat_eq_natCast]; omega)
  rw [hMul, Nat.mul_comm (5 ^ 9) r, Int.add_comm 9 (-Int.ofNat s)]

private theorem f128Mul_oneBillion_zero :
    VerifiedLibraries.Musl.Pure.f128Mul f128OneBillion 0#128 = 0#128 := by decide

private theorem f128Sub_zero_zero :
    VerifiedLibraries.Musl.Pure.f128Sub 0#128 0#128 = 0#128 := by decide

private theorem f128ToUInt32_zero_eq : FmtFp.f128ToUInt32 0#128 = 0#32 := by decide
private theorem f128OfUInt32_zero_eq : FmtFp.f128OfUInt32 0#32 = 0#128 := by decide
private theorem f128CmpLe_zero_zero : FmtFp.f128CmpLe 0#128 0#128 = 0#32 := by decide
private theorem f128IsNaN_zero_false : VerifiedLibraries.Musl.Pure.f128IsNaN 0#128 = false := by decide

private theorem fmtFpExtractAux_zero :
    fmtFpExtractAux f128SubSpecFn f128MulSpecFn 12 0#128 = [0#32] := by decide

private theorem bv64_add_mul4_succ (base : BitVec 64) (idx : Nat) :
    (base + BitVec.ofNat 64 (4 * idx)) + 4#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  congr 2

private theorem bv32_trunc_zext64_self (w : BitVec 32) :
    (BitVec.zeroExtend 64 w).truncate 32 = w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans w.isLt (by decide)), Nat.mod_eq_of_lt w.isLt]

private theorem bv32_zero_or_trunc (w : BitVec 32) :
    (0#32 ||| (BitVec.zeroExtend 64 w).truncate 32) = w := by
  rw [bv32_trunc_zext64_self, BitVec.zero_or]

private theorem bv32_slt_zero_eq_decide (w : BitVec 32) :
    w.slt 0#32 = decide (w.toInt < 0) := by
  rw [BitVec.slt]; simp

private theorem unpack_v128_post {postFn : List Val → SepProp} {P : BitVec 128 → Prop}
    {R : SepProp} {k : List Val → SepProp}
    (hMatch : ∀ rs, postFn rs = match rs with | [.v128 v] => ⌜P v⌝ | _ => ⌜False⌝)
    (h : ∀ v : BitVec 128, P v → R ⊢ k [.v128 v]) :
    ∀ rets : List Val, (postFn rets ∗ R) ⊢ k rets := by
  intro rets
  rw [hMatch rets]
  rcases rets with _ | ⟨r, _ | ⟨_, _⟩⟩
  · exact pure_sepConj_elim_left False.elim
  · cases r with
    | v128 v => exact pure_sepConj_elim_left (h v)
    | _ => exact pure_sepConj_elim_left False.elim
  · cases r <;> exact pure_sepConj_elim_left False.elim

/-! ## 4. Single-Iteration Symbolic Proof (`bFloatExtractLoop = 168`) -/

/-- Exact 1-iteration contract for `bFloatExtractLoop` (`b168`, `0x0a80`):
    stores `q = f128ToUInt32 yCur` at `big[zIdx]`, computes
    `yNext = f128Mul f128OneBillion (f128Sub yCur (f128OfUInt32 q))`, restores both 16-byte
    scratch slots (`ab 0 + 112`, `ab 0 + 288`) to `ptsToUninit`, preserves `v8.truncate 64`,
    and branches to `b168` (`yNext ≠ 0.0L`) or `b169` (`yNext == 0.0L`). -/
private theorem core_fp_extract_iter_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 fp e2Reg x22 x26 : BitVec 64} {v8 yCur : BitVec 128}
    {rIdx : Nat} {acc : List (BitVec 32)} {F : SepProp}
    (hZLt : rIdx + acc.length < 1844)
    (q : BitVec 32) (hq : q = FmtFp.f128ToUInt32 yCur)
    (diff : BitVec 128)
    (hdiff : diff = VerifiedLibraries.Musl.Pure.f128Sub yCur (FmtFp.f128OfUInt32 q))
    (hdiffNotNaN : VerifiedLibraries.Musl.Pure.f128IsNaN diff = false)
    (yNext : BitVec 128)
    (hyNext : yNext = VerifiedLibraries.Musl.Pure.f128Mul f128OneBillion diff)
    (hyNextNotNaN : VerifiedLibraries.Musl.Pure.f128IsNaN yNext = false)
    (hLoop : FmtFp.f128CmpLe yNext 0#128 ≠ 0#32 →
      ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (BigBufOwn (ab 0 + 464#64) rIdx rIdx (rIdx + (acc ++ [q]).length) (acc ++ [q]) ∗
       ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗
       ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtractLoop
        (coreFpExtractLoopArgs ab x21 x23 x25 fp v8' e2Reg x22 x26
          rIdx (rIdx + (acc ++ [q]).length) yNext))
    (hExit : FmtFp.f128CmpLe yNext 0#128 = 0#32 →
      ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (BigBufOwn (ab 0 + 464#64) rIdx rIdx (rIdx + (acc ++ [q]).length) (acc ++ [q]) ∗
       ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗
       ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatAfterExtract
        (coreFpExtractExitArgs ab x21 x23 x25 fp v8' e2Reg x22 x26
          rIdx (rIdx + (acc ++ [q]).length))) :
    (ExtractBuf (ab 0 + 464#64) rIdx acc ∗
     ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗
     ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtractLoop
      (coreFpExtractLoopArgs ab x21 x23 x25 fp v8 e2Reg x22 x26 rIdx (rIdx + acc.length) yCur) := by
  let zIdx := rIdx + acc.length
  let bigBase := ab 0 + 464#64
  refine Entails.trans (sepConj_mono (extractBuf_push_back bigBase rIdx acc hZLt) (Entails.refl _)) ?_
  unfold CoreFpWpBlk bFloatExtractLoop coreFpExtractLoopArgs
  prog_enter
  -- Op 0-1: store yCur to [ab 0 + 288]
  prog_steps
  -- Op 2: call __fixunstfsi(yCur)
  have hFix := printfCoreFpEnvCtx_calls_fixunstfsi symAddr sc vc
  prog_ext_call! hFix => rFix
  refine pure_sepConj_elim_left fun hrFix => ?_
  have hqFix : rFix = (q.zeroExtend 64) := by
    rw [hrFix, ← FmtFp.f128ToUInt32_eq_pure, ← hq]
  subst hqFix
  -- Op 3: preserveLow64 v8; Op 4..11: store q at big[zIdx], z += 4, build 10^9
  prog_steps
  rename_i v8_1 hv8_1
  -- Repack `ptsToU32 (bigBase + 4*zIdx) .full q` into `BigBufOwn` via wand
  have hPackBuf :
      (ptsTo (bigBase + BitVec.ofNat 64 (4 * (rIdx + acc.length))) .full (Val.encodeLE .w32 (.int .w32 q)) ∗
       (∀ₛ w : BitVec 32,
         ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (rIdx + acc.length))) .full w -∗
         BigBufOwn bigBase rIdx rIdx (rIdx + (acc ++ [w]).length) (acc ++ [w]))) ⊢
      BigBufOwn bigBase rIdx rIdx (rIdx + (acc ++ [q]).length) (acc ++ [q]) := by
    change (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * (rIdx + acc.length))) .full q ∗ _) ⊢ _
    rw [sepConj_comm]
    exact Entails.trans (sepConj_mono (sepForall_elim _ q) (Entails.refl _)) (sepImp_mp _ _)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hPackBuf (Entails.refl _)) ?_)
  -- Op 18: call __floatsitf(10^9)
  have hFlSi := printfCoreFpEnvCtx_calls_floatsitf symAddr sc vc
  prog_ext_call! hFlSi
  refine unpack_v128_post (fun rs => by rcases rs with _ | ⟨r | r | r, _ | _⟩ <;> rfl)
    fun r1e9 hr1e9 => ?_
  have hr1e9_eq : r1e9 = f128OneBillion := by
    rw [hr1e9]; exact f128OfInt32_oneBillion
  clear hr1e9; subst hr1e9_eq
  -- Op 19..25: preserveLow64, store f128OneBillion to [ab 0 + 112]
  prog_steps
  rename_i v8_2 hv8_2
  -- Op 26: call __floatunsitf(q)
  have hFlUi := printfCoreFpEnvCtx_calls_floatunsitf symAddr sc vc
  prog_ext_call! hFlUi
  refine unpack_v128_post (fun rs => by rcases rs with _ | ⟨r | r | r, _ | _⟩ <;> rfl)
    fun rQf hrQf => ?_
  have hrQf_eq : rQf = FmtFp.f128OfUInt32 q := by
    rw [hrQf, FmtFp.f128OfUInt32_eq_pure, bv32_trunc_zext64_self]
  clear hrQf; subst hrQf_eq
  -- Op 27..30: preserveLow64, orr16b qf qf, load [ab 0 + 288] = yCur
  prog_steps
  rename_i v8_3 hv8_3
  -- Op 31: call __subtf3(yCur, qf)
  have hSub := printfCoreFpEnvCtx_calls_subtf3 symAddr sc vc
  prog_ext_call! hSub
  refine unpack_v128_post (fun rs => by rcases rs with _ | ⟨r | r | r, _ | _⟩ <;> rfl)
    fun rSub hrSub => ?_
  have hrSub_eq : rSub = diff := by
    rw [BitVec.or_self, ← hdiff] at hrSub
    exact f128ResultEq_eq_of_not_nan hdiffNotNaN hrSub
  clear hrSub; rw [hrSub_eq]; clear hrSub_eq rSub
  -- Op 32..35: preserveLow64, orr16b diff diff, load [ab 0 + 112] = f128OneBillion
  prog_steps
  rename_i v8_4 hv8_4
  -- Op 36: call __multf3(f128OneBillion, diff)
  have hMul := printfCoreFpEnvCtx_calls_multf3 symAddr sc vc
  prog_ext_call! hMul
  · rw [BitVec.or_self]
    exact multf3CarryOk_oneBillion diff
  · refine unpack_v128_post (fun rs => by rcases rs with _ | ⟨r | r | r, _ | _⟩ <;> rfl)
      fun rMul hrMul => ?_
    have hrMul_eq : rMul = yNext := by
      rw [show word128OfBytesLE (List.take MemW.w128.bytes (List.drop 0 (leBytes128 f128OneBillion))) 0 =
          f128OneBillion by decide, BitVec.or_self, ← hyNext] at hrMul
      exact f128ResultEq_eq_of_not_nan hyNextNotNaN hrMul
    clear hrMul; rw [hrMul_eq]; clear hrMul_eq rMul
    -- Op 37..41: preserveLow64, load [ab 0 + 272] = 0#128, store yNext to [ab 0 + 288]
    prog_steps
    rename_i v8_5 hv8_5
    -- Op 42: call __netf2(yNext, 0#128)
    have hNe := printfCoreFpEnvCtx_calls_netf2 symAddr sc vc
    prog_ext_call! hNe => rNe
    refine pure_sepConj_elim_left fun hrNe => ?_
    have hrNe_eq : rNe = (FmtFp.f128CmpLe yNext 0#128).zeroExtend 64 := by
      rw [hrNe, FmtFp.f128CmpLe_eq_pure]
      rfl
    clear hrNe; subst hrNe_eq
    -- Op 43..48: preserveLow64, load [ab 0 + 288] = yNext, compare rNe != 0
    prog_steps
    rename_i v8_6 hv8_6
    have hv8_final : v8_6.truncate 64 = v8.truncate 64 := by
      rw [hv8_6, hv8_5, hv8_4, hv8_3, hv8_2, hv8_1]
    have hZNext : (bigBase + BitVec.ofNat 64 (4 * zIdx)) + 4#64 =
        bigBase + BitVec.ofNat 64 (4 * (rIdx + (acc ++ [q]).length)) := by
      rw [bv64_add_mul4_succ]
      congr 2; simp [zIdx, Nat.add_assoc]
    -- Downgrade [ab 0 + 112] and [ab 0 + 288] back to ptsToUninit 16
    have hDown :
        (ptsToU128 (ab 0 + 112#64) .full f128OneBillion ∗
         ptsToU128 (ab 0 + 288#64) .full yNext) ⊢
        |==> (ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 288#64) 16) :=
      ProofLib.Arm64.V5.bupd_pair
        (ptsToU128_to_uninit (ab 0 + 112#64) f128OneBillion)
        (ptsToU128_to_uninit (ab 0 + 288#64) yNext)
    by_cases hCmp : FmtFp.f128CmpLe yNext 0#128 = 0#32
    · simp only [hCmp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [hZNext]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hDown (Entails.refl _))
          (Entails.trans (bupd_frame_r _ _)
            (Entails.trans (bupd_mono (Entails.trans (by sep_perm) (hExit hCmp v8_6 hv8_final)))
              coreFpWpBlk_bFloatAfterExtract_bupd)))
    · simp only [bne_iff_ne, ne_eq, hCmp, not_false_eq_true, ↓reduceIte]
      rw [hZNext]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hDown (Entails.refl _))
          (Entails.trans (bupd_frame_r _ _)
            (Entails.trans (bupd_mono (Entails.trans (by sep_perm) (hLoop hCmp v8_6 hv8_final)))
              coreFpWpBlk_bFloatExtractLoop_bupd)))

/-! ## 5. Bounded Induction (`rem = 10 - k`, `1..11` Iterations) -/

/-- Exact extraction loop proof for all nonzero `mkNormF128 n (-s)` (`k ≤ 10`, `s = 84 - 9*k`
    for `k ≤ 9`, `s = 0` for `k = 10`), matching `fmtFpExtractAux` step-for-step. -/
private theorem core_fp_extract_loop_pos_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 fp e2Reg x22 x26 : BitVec 64}
    {rIdx : Nat} {F : SepProp} (hrBound : rIdx + 11 ≤ 1844) :
    ∀ (rem k n : Nat) (acc : List (BitVec 32)) (v8 : BitVec 128),
      rem = 10 - k → k ≤ 10 → acc.length = k →
      0 < n →
      (k = 0 → n < 2 ^ 113) →
      (1 ≤ k → k ≤ 9 → n < BASE * 2 ^ (84 - 9 * k)) →
      (k = 10 → n < BASE) →
      LimbsLtBase acc →
      let s := if k ≤ 9 then 84 - 9 * k else 0
      let yCur := mkNormF128 n (-Int.ofNat s)
      let rest := fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - k) yCur
      let limbs := acc ++ rest
      (rest ≠ [] ∧ rest.length ≤ 11 - k ∧ LimbsLtBase limbs ∧ rest.getLastD 0#32 ≠ 0#32 →
        ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
        (BigBufOwn (ab 0 + 464#64) rIdx rIdx (rIdx + limbs.length) limbs ∗
         ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗
         ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatAfterExtract
          (coreFpExtractExitArgs ab x21 x23 x25 fp v8' e2Reg x22 x26 rIdx (rIdx + limbs.length))) →
      (ExtractBuf (ab 0 + 464#64) rIdx acc ∗
       ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗
       ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtractLoop
        (coreFpExtractLoopArgs ab x21 x23 x25 fp v8 e2Reg x22 x26 rIdx (rIdx + acc.length) yCur) := by
  intro rem
  induction rem with
  | zero =>
    intro k n acc v8 hrem hk haccLen hn_pos _ _ h10 hAccLt
    dsimp only
    intro hScale
    have hk10 : k = 10 := by omega
    subst hk10
    simp only [show ¬ (10 ≤ 9) by omega, ↓reduceIte] at hScale ⊢
    have hn_lt : n < BASE := h10 rfl
    have hn_lt113 : n < 2 ^ 113 := Nat.lt_trans hn_lt (by decide)
    have hn_lt32 : n < 2 ^ 32 := Nat.lt_trans hn_lt (by decide)
    let q : BitVec 32 := BitVec.ofNat 32 n
    have hq_eq : FmtFp.f128ToUInt32 (mkNormF128 n (-Int.ofNat 0)) = q := by
      simpa [q] using f128ToUInt32_mkNormF128 n 0 hn_lt113 (by omega) (by simpa using hn_lt32)
    have hsub_spec : f128SubSpecFn (mkNormF128 n (-Int.ofNat 0)) (FmtFp.f128OfUInt32 q) = 0#128 := by
      have h0 : mkNormF128 0 (-Int.ofNat 0) = 0#128 := by simp [mkNormF128]
      have h := f128SubSpecFn_intPart n 0 hn_lt113 (by omega) (by simpa using hn_lt32)
      rw [Nat.pow_zero, Nat.div_one, Nat.mod_one, h0] at h
      exact h
    have hsub_pure : VerifiedLibraries.Musl.Pure.f128Sub (mkNormF128 n (-Int.ofNat 0)) (FmtFp.f128OfUInt32 q) = 0#128 := by
      rw [← f128SubSpecFn_eq_pure _ _ (f128IsNaN_f128OfUInt32 q), hsub_spec]
    have hmul_pure : VerifiedLibraries.Musl.Pure.f128Mul f128OneBillion 0#128 = 0#128 :=
      f128Mul_oneBillion_zero
    have hrest_eq : fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - 10)
        (mkNormF128 n (-Int.ofNat 0)) = [q] := by
      have hmul0 : f128MulSpecFn 0#128 f128OneBillion = 0#128 := by decide
      have hcmp0 : (FmtFp.f128CmpLe 0#128 0#128 == 0#32) = true := by decide
      simp only [show 12 - 10 = 2 from rfl, fmtFpExtractAux, hq_eq, hsub_spec, hmul0, hcmp0, ↓reduceIte]
    have hq_lt_base : q.toNat < BASE := by
      simp only [q, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt32]; exact hn_lt
    have hq_ne0 : q ≠ 0#32 := fun h => by
      have h0 := congrArg BitVec.toNat h
      simp only [q, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt32] at h0; simp at h0; omega
    have hLimbsLt : LimbsLtBase (acc ++ [q]) := by
      intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact hAccLt l h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hq_lt_base
    refine core_fp_extract_iter_ok (by omega) q hq_eq.symm 0#128 hsub_pure.symm
      f128IsNaN_zero_false 0#128 hmul_pure.symm f128IsNaN_zero_false
      (fun hNe => absurd f128CmpLe_zero_zero hNe)
      (fun _ v8' hv8' => by
        rw [hrest_eq] at hScale
        exact hScale ⟨by simp, by simp, hLimbsLt, by simpa using hq_ne0⟩ v8' hv8')
  | succ rem ih =>
    intro k n acc v8 hrem hk haccLen hn_pos h0 h19 _ hAccLt
    dsimp only
    intro hScale
    have hk9 : k ≤ 9 := by omega
    simp only [hk9, ↓reduceIte] at hScale ⊢
    let s := 84 - 9 * k
    have hs_le : s ≤ 84 := by omega
    have hn_lt113 : n < 2 ^ 113 := by
      by_cases hk0 : k = 0
      · exact h0 hk0
      · have h1 := h19 (by omega) hk9
        have h2 : BASE * 2 ^ (84 - 9 * k) ≤ BASE * 2 ^ 75 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        have h3 : BASE * 2 ^ 75 < 2 ^ 113 := by decide
        exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_of_lt h3))
    have hq_lt_base : n / 2 ^ s < BASE := by
      by_cases hk0 : k = 0
      · subst hk0
        have h1 : n < 2 ^ 113 := h0 rfl
        have h2 : 2 ^ 113 < BASE * 2 ^ 84 := by decide
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_trans h1 h2)
      · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h19 (by omega) hk9)
    have hq_lt32 : n / 2 ^ s < 2 ^ 32 := Nat.lt_trans hq_lt_base (by decide)
    let q : BitVec 32 := BitVec.ofNat 32 (n / 2 ^ s)
    let r := n % 2 ^ s
    have hr_lt : r < 2 ^ s := Nat.mod_lt n (Nat.pow_pos (by omega))
    have hr_lt113 : r < 2 ^ 113 := Nat.lt_trans hr_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    have hr5_lt : r * 5 ^ 9 < 2 ^ 113 := by
      have h1 : r * 5 ^ 9 < 2 ^ s * 5 ^ 9 := Nat.mul_lt_mul_of_pos_right hr_lt (by decide)
      have h2 : 2 ^ s * 5 ^ 9 ≤ 2 ^ 84 * 5 ^ 9 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hs_le)
      have h3 : 2 ^ 84 * 5 ^ 9 < 2 ^ 113 := by decide
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_of_lt h3))
    have hq_eq : FmtFp.f128ToUInt32 (mkNormF128 n (-Int.ofNat s)) = q :=
      f128ToUInt32_mkNormF128 n s hn_lt113 hs_le hq_lt32
    have hsub_spec : f128SubSpecFn (mkNormF128 n (-Int.ofNat s)) (FmtFp.f128OfUInt32 q) =
        mkNormF128 r (-Int.ofNat s) :=
      f128SubSpecFn_intPart n s hn_lt113 hs_le hq_lt32
    have hsub_pure : VerifiedLibraries.Musl.Pure.f128Sub (mkNormF128 n (-Int.ofNat s)) (FmtFp.f128OfUInt32 q) =
        mkNormF128 r (-Int.ofNat s) := by
      rw [← f128SubSpecFn_eq_pure _ _ (f128IsNaN_f128OfUInt32 q), hsub_spec]
    have hdiff_not_nan : VerifiedLibraries.Musl.Pure.f128IsNaN (mkNormF128 r (-Int.ofNat s)) = false :=
      f128IsNaN_mkNormF128 r (-Int.ofNat s) hr_lt113
        (fun _ => by simp only [Int.ofNat_eq_natCast]; omega)
        (fun hnz => by
          have hlog := log2_le_of_lt_pow2 hnz hr_lt113
          simp only [Int.ofNat_eq_natCast]; omega)
    let yNext := mkNormF128 (r * 5 ^ 9) (-Int.ofNat s + 9)
    have hmul_pure : VerifiedLibraries.Musl.Pure.f128Mul f128OneBillion (mkNormF128 r (-Int.ofNat s)) = yNext :=
      f128Mul_oneBillion_comm_mkNormF128 r s hr_lt113 hr5_lt hs_le
    have hmul_spec : f128MulSpecFn (mkNormF128 r (-Int.ofNat s)) f128OneBillion = yNext := by
      rw [f128OneBillion_eq_mkNorm]
      exact f128MulSpecFn_exact r (5 ^ 9) (-Int.ofNat s) 9 hr_lt113 (by decide) hr5_lt
        (fun _ => by simp only [Int.ofNat_eq_natCast]; omega)
        (fun hnz => by
          have hlog := log2_le_of_lt_pow2 hnz hr_lt113
          simp only [Int.ofNat_eq_natCast]; omega)
        (fun _ => by decide) (fun _ => by decide)
        (fun _ => by simp only [Int.ofNat_eq_natCast]; omega)
        (fun hnz => by
          have hlog := log2_le_of_lt_pow2 hnz hr5_lt
          simp only [Int.ofNat_eq_natCast]; omega)
    have hyNext_not_nan : VerifiedLibraries.Musl.Pure.f128IsNaN yNext = false :=
      f128IsNaN_mkNormF128 (r * 5 ^ 9) (-Int.ofNat s + 9) hr5_lt
        (fun _ => by simp only [Int.ofNat_eq_natCast]; omega)
        (fun hnz => by
          have hlog := log2_le_of_lt_pow2 hnz hr5_lt
          simp only [Int.ofNat_eq_natCast]; omega)
    have hcmp_eq : (FmtFp.f128CmpLe yNext 0#128 == 0#32) = (r == 0) := by
      rw [f128CmpLe_mkNormF128_zero (r * 5 ^ 9) (-Int.ofNat s + 9) hr5_lt
        (fun _ => by simp only [Int.ofNat_eq_natCast]; omega)
        (fun hnz => by
          have hlog := log2_le_of_lt_pow2 hnz hr5_lt
          simp only [Int.ofNat_eq_natCast]; omega)]
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hnz : r * 5 ^ 9 ≠ 0 := Nat.mul_ne_zero hr0 (by decide)
        simp [beq_false_of_ne hr0, beq_false_of_ne hnz]
    have hAccQ_lt : LimbsLtBase (acc ++ [q]) := by
      intro l hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact hAccLt l h1
      · simp only [List.mem_singleton] at h2; subst h2
        simp only [q, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32]; exact hq_lt_base
    have hfuel : 12 - k = (12 - (k + 1)) + 1 := by omega
    have hrest_unfold :
        fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - k) (mkNormF128 n (-Int.ofNat s)) =
          if r == 0 then [q]
          else q :: fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - (k + 1)) yNext := by
      rw [hfuel, fmtFpExtractAux]
      dsimp only
      rw [hq_eq, hsub_spec, hmul_spec, hcmp_eq]
    refine core_fp_extract_iter_ok (by omega) q hq_eq.symm
      (mkNormF128 r (-Int.ofNat s)) hsub_pure.symm hdiff_not_nan
      yNext hmul_pure.symm hyNext_not_nan ?_ ?_
    · -- Loop continues (`yNext ≠ 0.0L`, hence `r ≠ 0`)
      intro hCmpNe v8' hv8'
      have hr_ne0 : r ≠ 0 := fun hr0 => by
        have h0 : (FmtFp.f128CmpLe yNext 0#128 == 0#32) = true := by rw [hcmp_eq, hr0]; rfl
        exact hCmpNe (eq_of_beq h0)
      have hrest_cons :
          fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - k) (mkNormF128 n (-Int.ofNat s)) =
            q :: fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - (k + 1)) yNext := by
        rw [hrest_unfold, show (r == 0) = false by simp [hr_ne0]]; rfl
      rw [← extractBuf_snoc (ab 0 + 464#64) rIdx acc q]
      by_cases hk8 : k ≤ 8
      · have hs_next : (-Int.ofNat s + 9) = -Int.ofNat (84 - 9 * (k + 1)) := by
          dsimp only [s]; simp only [Int.ofNat_eq_natCast]; omega
        have hyNext_eq : yNext = mkNormF128 (r * 5 ^ 9) (-Int.ofNat (84 - 9 * (k + 1))) := by
          dsimp only [yNext]; rw [hs_next]
        have hr5_bd : r * 5 ^ 9 < BASE * 2 ^ (84 - 9 * (k + 1)) := by
          have hbase : BASE = 5 ^ 9 * 2 ^ 9 := by decide
          rw [hbase, Nat.mul_assoc, ← Nat.pow_add,
            show 9 + (84 - 9 * (k + 1)) = s by omega, Nat.mul_comm (5 ^ 9)]
          exact Nat.mul_lt_mul_of_pos_right hr_lt (by decide)
        rw [hyNext_eq]
        have hrec := ih (k + 1) (r * 5 ^ 9) (acc ++ [q]) v8'
          (by omega) (by omega) (by simp [haccLen])
          (Nat.mul_pos (Nat.pos_of_ne_zero hr_ne0) (by decide))
          (fun h => by omega) (fun _ _ => hr5_bd) (fun h => by omega) hAccQ_lt
        dsimp only at hrec
        simp only [show k + 1 ≤ 9 by omega, ↓reduceIte] at hrec
        refine hrec fun ⟨hne, hlen, hltb, hlast⟩ v8'' hv8'' => ?_
        have hv8_tr : v8''.truncate 64 = v8.truncate 64 := by rw [hv8'', hv8']
        have hAppEq : (acc ++ [q]) ++
            fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - (k + 1))
              (mkNormF128 (r * 5 ^ 9) (-Int.ofNat (84 - 9 * (k + 1)))) =
            acc ++ fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - k)
              (mkNormF128 n (-Int.ofNat s)) := by
          rw [hrest_cons, hyNext_eq, List.append_assoc]; rfl
        have hLastCons :
            (fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - k)
              (mkNormF128 n (-Int.ofNat s))).getLastD 0#32 ≠ 0#32 := by
          rw [hrest_cons, hyNext_eq]
          cases htl : fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - (k + 1))
              (mkNormF128 (r * 5 ^ 9) (-Int.ofNat (84 - 9 * (k + 1)))) with
          | nil => exact absurd htl hne
          | cons hd tl => rw [htl] at hlast; simpa [List.getLastD] using hlast
        have hLenCons :
            (fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - k)
              (mkNormF128 n (-Int.ofNat s))).length ≤ 11 - k := by
          rw [hrest_cons, hyNext_eq, List.length_cons]; omega
        rw [hAppEq] at hltb ⊢
        exact hScale ⟨by rw [hrest_cons]; simp, hLenCons, hltb, hLastCons⟩ v8'' hv8_tr
      · have hk9_eq : k = 9 := by omega
        subst hk9_eq
        have hr56_lt : r * 5 ^ 9 * 2 ^ 6 < BASE := by
          have : r < 8 := hr_lt
          have h1 : r * (5 ^ 9 * 2 ^ 6) < 8 * (5 ^ 9 * 2 ^ 6) :=
            Nat.mul_lt_mul_of_pos_right this (by decide)
          have h2 : 8 * (5 ^ 9 * 2 ^ 6) = BASE := by decide
          omega
        have hyNext_eq : yNext = mkNormF128 (r * 5 ^ 9 * 2 ^ 6) (-Int.ofNat 0) := by
          have hsc := mkNormF128_scale_pow2 (r * 5 ^ 9) 6 6 (Nat.lt_trans hr56_lt (by decide))
          have hsc_e : (6 - Int.ofNat 6 : Int) = -Int.ofNat 0 := by decide
          have he_eq : (-Int.ofNat s + 9 : Int) = 6 := by decide
          rw [hsc_e] at hsc
          dsimp only [yNext]
          rw [he_eq, ← hsc]
        rw [hyNext_eq]
        have hrec := ih 10 (r * 5 ^ 9 * 2 ^ 6) (acc ++ [q]) v8'
          (by omega) (by omega) (by simp [haccLen])
          (Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hr_ne0) (by decide)) (by decide))
          (fun h => by omega) (fun _ h => by omega) (fun _ => hr56_lt) hAccQ_lt
        dsimp only at hrec
        simp only [show ¬ (10 ≤ 9) by omega, ↓reduceIte] at hrec
        refine hrec fun ⟨hne, hlen, hltb, hlast⟩ v8'' hv8'' => ?_
        have hv8_tr : v8''.truncate 64 = v8.truncate 64 := by rw [hv8'', hv8']
        have hAppEq : (acc ++ [q]) ++
            fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - 10)
              (mkNormF128 (r * 5 ^ 9 * 2 ^ 6) (-Int.ofNat 0)) =
            acc ++ fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - 9)
              (mkNormF128 n (-Int.ofNat s)) := by
          rw [hrest_cons, hyNext_eq, List.append_assoc]; rfl
        have hLastCons :
            (fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - 9)
              (mkNormF128 n (-Int.ofNat s))).getLastD 0#32 ≠ 0#32 := by
          rw [hrest_cons, hyNext_eq]
          cases htl : fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - 10)
              (mkNormF128 (r * 5 ^ 9 * 2 ^ 6) (-Int.ofNat 0)) with
          | nil => exact absurd htl hne
          | cons hd tl => rw [htl] at hlast; simpa [List.getLastD] using hlast
        have hLenCons :
            (fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - 9)
              (mkNormF128 n (-Int.ofNat s))).length ≤ 11 - 9 := by
          rw [hrest_cons, hyNext_eq, List.length_cons, show (12 - (9 + 1) : Nat) = 12 - 10 from rfl]; omega
        rw [hAppEq] at hltb ⊢
        exact hScale ⟨by rw [hrest_cons]; simp, hLenCons, hltb, hLastCons⟩ v8'' hv8_tr
    · -- Loop exits (`yNext == 0.0L`, hence `r = 0`)
      intro hCmpEq v8' hv8'
      have hr0 : r = 0 := by
        have h0 : (r == 0) = true := by rw [← hcmp_eq, hCmpEq]; rfl
        exact eq_of_beq h0
      have hrest_sing :
          fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - k) (mkNormF128 n (-Int.ofNat s)) = [q] := by
        rw [hrest_unfold, hr0]; rfl
      have hdiv_exact : (n / 2 ^ s) * 2 ^ s = n := by
        have hdm := Nat.div_add_mod n (2 ^ s)
        dsimp only [r] at hr0
        rw [hr0, Nat.add_zero, Nat.mul_comm] at hdm
        exact hdm
      have hq_ne0 : q ≠ 0#32 := fun h => by
        have h0 := congrArg BitVec.toNat h
        simp only [q, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32] at h0
        have hz : n / 2 ^ s = 0 := by simpa using h0
        rw [hz, Nat.zero_mul] at hdiv_exact; omega
      rw [hrest_sing] at hScale
      exact hScale ⟨by simp, by simp; omega, hAccQ_lt, by simpa using hq_ne0⟩ v8' hv8'

/-! ## 6. Public Phase-2 Theorems (`bFloatExtract = 167` → `bFloatAfterExtract = 169`) -/

/-- For every `binary128` value `y`, the scaled value `y3` entering `bFloatExtract` (`b167`) is an
    exact `mkNormF128 m (-84)` with `m < 2^113` (`m = 0` when `y = ±0.0`, and `2^112 ≤ m < 2^113`
    otherwise). -/
public theorem fmtFp_yScaled_eq_mkNormF128 (y : BitVec 128) :
    let yAbs := FmtFp.f128Abs y
    let (y1, _) := f128FrexpNonneg yAbs
    let y2 := f128AddSpecFn y1 y1
    let y3 := if FmtFp.f128CmpLe y2 0#128 != 0#32 then f128MulSpecFn y2 f128Pow2_28 else y2
    ∃ m : Nat, m < 2 ^ 113 ∧ y3 = mkNormF128 m (-Int.ofNat 84) := by
  intro yAbs
  by_cases hZero : FmtFp.f128IsZero y = true
  · refine ⟨0, by decide, ?_⟩
    have hAbsZ : FmtFp.f128IsZero yAbs = true := by
      unfold FmtFp.f128IsZero; rw [f128Exp_abs, f128Mant_abs]; exact hZero
    have hFrexp : f128FrexpNonneg yAbs = (0#128, 0#32) := by
      unfold f128FrexpNonneg; simp [hAbsZ]
    have hAdd0 : f128AddSpecFn 0#128 0#128 = 0#128 := by decide
    have hCmp0 : (FmtFp.f128CmpLe 0#128 0#128 != 0#32) = false := by decide
    have hMk0 : mkNormF128 0 (-Int.ofNat 84) = 0#128 := by simp [mkNormF128]
    show (let y1 := (f128FrexpNonneg yAbs).1; let y2 := f128AddSpecFn y1 y1;
      if FmtFp.f128CmpLe y2 0#128 != 0#32 then f128MulSpecFn y2 f128Pow2_28 else y2) =
        mkNormF128 0 (-Int.ofNat 84)
    rw [hFrexp]; dsimp only
    rw [hAdd0, hCmp0, hMk0]; rfl
  · have hNotZero : FmtFp.f128IsZero y = false := by
      cases hc : FmtFp.f128IsZero y <;> simp [hc] at hZero ⊢
    let rawExp := (FmtFp.f128Exp y).toNat
    let rawSig := (FmtFp.f128Mant y).toNat
    let m_norm := if rawExp == 0 then rawSig * 2 ^ (112 - Nat.log2 rawSig) else 2 ^ 112 + rawSig
    have hMant_lt : rawSig < 2 ^ 112 := (FmtFp.f128Mant y).isLt
    have hAbs_exp : FmtFp.f128Exp yAbs = FmtFp.f128Exp y := f128Exp_abs y
    have hAbs_mant : FmtFp.f128Mant yAbs = FmtFp.f128Mant y := f128Mant_abs y
    have hAbs_nz : FmtFp.f128IsZero yAbs = false := by
      unfold FmtFp.f128IsZero; rw [hAbs_exp, hAbs_mant]; exact hNotZero
    have hm_bounds : 2 ^ 112 ≤ m_norm ∧ m_norm < 2 ^ 113 := by
      dsimp only [m_norm]
      by_cases he0 : rawExp = 0
      · have hsig_nz : rawSig ≠ 0 := fun h0 => by
          unfold FmtFp.f128IsZero at hNotZero
          have h1 : FmtFp.f128Exp y = 0#15 := BitVec.eq_of_toNat_eq he0
          have h2 : FmtFp.f128Mant y = 0#112 := BitVec.eq_of_toNat_eq h0
          simp [h1, h2] at hNotZero
        have hk_lt : Nat.log2 rawSig < 112 := by
          have := log2_le_of_lt_pow2 hsig_nz hMant_lt; omega
        simp only [he0, beq_self_eq_true, ↓reduceIte]
        constructor
        · have h1 := Nat.mul_le_mul_right (2 ^ (112 - Nat.log2 rawSig)) (Nat.log2_self_le hsig_nz)
          rw [← Nat.pow_add, show Nat.log2 rawSig + (112 - Nat.log2 rawSig) = 112 by omega] at h1
          exact h1
        · have h1 := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self : rawSig < 2 ^ (Nat.log2 rawSig + 1))
            (Nat.pow_pos (by omega) : 0 < 2 ^ (112 - Nat.log2 rawSig))
          rw [← Nat.pow_add, show Nat.log2 rawSig + 1 + (112 - Nat.log2 rawSig) = 113 by omega] at h1
          exact h1
      · simp only [show (rawExp == 0) = false by simp [he0], Bool.false_eq_true, ↓reduceIte]
        have : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
        omega
    have hlog : Nat.log2 m_norm = 112 :=
      Nat.le_antisymm (log2_le_of_lt_pow2 (by omega) hm_bounds.2)
        ((Nat.le_log2 (by omega)).mpr hm_bounds.1)
    have hFrexp1 : (f128FrexpNonneg yAbs).1 = mkNormF128 m_norm (-113) := by
      unfold f128FrexpNonneg mkNormF128
      rw [hAbs_nz, hAbs_exp, hAbs_mant, hlog]
      simp only [Bool.false_eq_true, ↓reduceIte, show (m_norm == 0) = false by simp; omega,
        show ((-113 : Int) + Int.ofNat 112 + 16383).toNat = 0x3ffe by decide,
        Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      by_cases he0 : rawExp = 0
      · have hexp0 : FmtFp.f128Exp y = 0#15 := BitVec.eq_of_toNat_eq he0
        simp only [hexp0, he0, beq_self_eq_true, ↓reduceIte, m_norm, rawSig]
      · have hexp_nz : (FmtFp.f128Exp y == 0#15) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h; exact he0 (by change (FmtFp.f128Exp y).toNat = 0; rw [h]; rfl)
        simp only [hexp_nz, show (rawExp == 0) = false by simp [he0], Bool.false_eq_true, ↓reduceIte,
          m_norm, rawSig, Nat.add_sub_cancel_left]
    have hy2 : f128AddSpecFn (mkNormF128 m_norm (-113)) (mkNormF128 m_norm (-113)) =
        mkNormF128 m_norm (-112) := by
      simpa using f128AddSpecFn_double m_norm (-113) (by omega) hm_bounds.2
        (by rw [hlog]; decide) (by rw [hlog]; decide)
    have hcmp : (FmtFp.f128CmpLe (mkNormF128 m_norm (-112)) 0#128 != 0#32) = true := by
      have h := f128CmpLe_mkNormF128_zero m_norm (-112) hm_bounds.2
        (fun _ => by rw [hlog]; decide) (fun _ => by rw [hlog]; decide)
      rw [show (m_norm == 0) = false by simp; omega] at h
      simp [bne, h]
    have hy3 : f128MulSpecFn (mkNormF128 m_norm (-112)) f128Pow2_28 =
        mkNormF128 m_norm (-Int.ofNat 84) := by
      rw [show f128Pow2_28 = mkNormF128 1 28 by decide]
      simpa using f128MulSpecFn_exact m_norm 1 (-112) 28 hm_bounds.2 (by decide)
        (by simpa using hm_bounds.2)
        (fun _ => by rw [hlog]; decide) (fun _ => by rw [hlog]; decide)
        (fun _ => by decide) (fun _ => by decide)
        (fun _ => by simp only [Nat.mul_one, hlog]; decide)
        (fun _ => by simp only [Nat.mul_one, hlog]; decide)
    refine ⟨m_norm, hm_bounds.2, ?_⟩
    show (let y1 := (f128FrexpNonneg yAbs).1; let y2 := f128AddSpecFn y1 y1;
      if FmtFp.f128CmpLe y2 0#128 != 0#32 then f128MulSpecFn y2 f128Pow2_28 else y2) =
        mkNormF128 m_norm (-Int.ofNat 84)
    simp only [hFrexp1, hy2, hcmp, ↓reduceIte]
    exact hy3

/-- Phase 2 (`bFloatExtract = 167` → `bFloatExtractLoop = 168` → `bFloatAfterExtract = 169`) of
    `fmt_fp` inlined inside `printf_core`:
    initializes `r = a = z = big + (e2 < 0 ? 0 : 1728)`, extracts all base-$10^9$ limbs of
    `yScaled = mkNormF128 m (-84)` (`m < 2^113`, covering both `0#128` and every finite nonzero
    scaled `binary128` significand) in `1..11` iterations matching `fmtFpExtractAux`, restores
    both 16-byte scratch slots (`ab 0 + 112`, `ab 0 + 288`) to `ptsToUninit`, and hands off to
    the scaling continuation `hScale` at `bFloatAfterExtract` (`b169`). -/
public theorem core_fp_extract_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 fp e2Reg x22 x26 : BitVec 64} {v8 yScaled : BitVec 128}
    {F : SepProp}
    (hScaled : ∃ m : Nat, m < 2 ^ 113 ∧ yScaled = mkNormF128 m (-Int.ofNat 84))
    (hScale :
      let rIdx : Nat := if (e2Reg.truncate 32).toInt < 0 then 0 else 1728
      let limbs := fmtFpExtractAux f128SubSpecFn f128MulSpecFn 12 yScaled
      limbs ≠ [] ∧ limbs.length ≤ 11 ∧ LimbsLtBase limbs ∧
      (yScaled = 0#128 → limbs = [0#32]) ∧
      (yScaled ≠ 0#128 → limbs.getLastD 0#32 ≠ 0#32) →
      ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (BigBufOwn (ab 0 + 464#64) rIdx rIdx (rIdx + limbs.length) limbs ∗
       ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗
       ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatAfterExtract
        (coreFpExtractExitArgs ab x21 x23 x25 fp v8' e2Reg x22 x26 rIdx (rIdx + limbs.length))) :
    (ptsToUninit (ab 0 + 464#64) 7376 ∗
     ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗
     ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtract
      (coreFpExtractArgs x21 x23 x25 fp v8 e2Reg x22 x26 yScaled) := by
  let rIdx : Nat := if (e2Reg.truncate 32).toInt < 0 then 0 else 1728
  have hrBound : rIdx + 11 ≤ 1844 := by
    dsimp only [rIdx]; split <;> omega
  have hrOffEq :
      (if (e2Reg.truncate 32).slt 0#32 = true then 0#64 else 6912#64) =
        BitVec.ofNat 64 (4 * rIdx) := by
    rw [bv32_slt_zero_eq_decide]
    dsimp only [rIdx]
    by_cases hNeg : (e2Reg.truncate 32).toInt < 0
    · simp only [hNeg, decide_true, ↓reduceIte]
    · simp only [hNeg, decide_false, Bool.false_eq_true, ↓reduceIte]
  unfold CoreFpWpBlk bFloatExtract coreFpExtractArgs
  prog_steps_block
  rw [hrOffEq]
  change (ptsToUninit (ab 0 + 464#64) 7376 ∗
      ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗
      ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtractLoop
      (coreFpExtractLoopArgs ab x21 x23 x25 fp v8 e2Reg x22 x26 rIdx (rIdx + ([] : List (BitVec 32)).length) yScaled)
  rw [← extractBuf_nil (ab 0 + 464#64) rIdx]
  rcases hScaled with ⟨m, hm_lt, hyEq⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hy0 : yScaled = 0#128 := by rw [hyEq]; simp [mkNormF128]
    subst hy0
    refine core_fp_extract_iter_ok (by simp; omega) 0#32 f128ToUInt32_zero_eq.symm
      0#128 (by rw [f128OfUInt32_zero_eq, f128Sub_zero_zero]) f128IsNaN_zero_false
      0#128 f128Mul_oneBillion_zero.symm f128IsNaN_zero_false
      (fun hNe => absurd f128CmpLe_zero_zero hNe)
      (fun _ v8' hv8' => by
        dsimp only [rIdx] at hScale ⊢
        simp only [fmtFpExtractAux_zero, List.nil_append] at hScale ⊢
        refine hScale ⟨by simp, by decide, ?_, fun _ => trivial, fun h => absurd rfl h⟩ v8' hv8'
        intro l hl; simp only [List.mem_singleton] at hl; subst hl; decide)
  · subst hyEq
    have hNotZero : mkNormF128 m (-Int.ofNat 84) ≠ 0#128 := fun h0 => by
      have hf := mkNormF128_fields m (-Int.ofNat 84) (Nat.pos_of_ne_zero hm0) hm_lt
        (by simp only [Int.ofNat_eq_natCast]; omega)
        (by have := log2_le_of_lt_pow2 hm0 hm_lt; simp only [Int.ofNat_eq_natCast]; omega)
      rcases hf with ⟨_, hExp, _, hExpLo, _, _, _, _⟩
      rw [h0] at hExp; simp [FmtFp.f128Exp] at hExp; omega
    have hLoop := core_fp_extract_loop_pos_ok (onExit := onExit) (symAddr := symAddr)
      (sc := sc) (vc := vc) (ab := ab) (post := post)
      (x21 := x21) (x23 := x23) (x25 := x25) (fp := fp) (e2Reg := e2Reg) (x22 := x22) (x26 := x26)
      (rIdx := rIdx) (F := F) hrBound 10 0 m [] v8 rfl (by omega) rfl
      (Nat.pos_of_ne_zero hm0) (fun _ => hm_lt) (fun h => by omega) (fun h => by omega)
      (fun _ hl => by simp at hl)
    dsimp only at hLoop
    simp only [show (0 : Nat) ≤ 9 by decide, ↓reduceIte, Nat.mul_zero, Nat.sub_zero,
      List.nil_append] at hLoop
    exact hLoop fun ⟨hne, hlen, hltb, hlast⟩ v8' hv8' =>
      hScale ⟨hne, hlen, hltb, fun h0 => absurd h0 hNotZero, fun _ => hlast⟩ v8' hv8'

/-- Convenience specialization of `core_fp_extract_ok` for any finite `binary128` input `y`
    (`f128Exp y ≠ 0x7fff#15`) scaled as in `FmtFpModel.fmtFpDecBytes`. -/
public theorem core_fp_extract_of_finite_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 fp e2Reg x22 x26 : BitVec 64} {v8 y yScaled : BitVec 128}
    {F : SepProp}
    (hNotSpecial : FmtFp.f128Exp y ≠ 0x7fff#15)
    (hyScaled :
      let y1 := (f128FrexpNonneg (FmtFp.f128Abs y)).1
      let y2 := f128AddSpecFn y1 y1
      yScaled = if FmtFp.f128CmpLe y2 0#128 != 0#32 then f128MulSpecFn y2 f128Pow2_28 else y2)
    (hScale :
      let rIdx : Nat := if (e2Reg.truncate 32).toInt < 0 then 0 else 1728
      let limbs := fmtFpExtractAux f128SubSpecFn f128MulSpecFn 12 yScaled
      limbs ≠ [] ∧ limbs.length ≤ 11 ∧ LimbsLtBase limbs ∧
      (yScaled = 0#128 → limbs = [0#32]) ∧
      (yScaled ≠ 0#128 → limbs.getLastD 0#32 ≠ 0#32) →
      ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (BigBufOwn (ab 0 + 464#64) rIdx rIdx (rIdx + limbs.length) limbs ∗
       ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗
       ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatAfterExtract
        (coreFpExtractExitArgs ab x21 x23 x25 fp v8' e2Reg x22 x26 rIdx (rIdx + limbs.length))) :
    (ptsToUninit (ab 0 + 464#64) 7376 ∗
     ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗
     ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatExtract
      (coreFpExtractArgs x21 x23 x25 fp v8 e2Reg x22 x26 yScaled) := by
  have _ := hNotSpecial
  have hS := fmtFp_yScaled_eq_mkNormF128 y
  dsimp only at hS hyScaled
  rw [← hyScaled] at hS
  exact core_fp_extract_ok hS hScale

end VerifiedLibraries.Musl.Snprintf.Zig
