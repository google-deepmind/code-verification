/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineConvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineDeconvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslBitCodecProofs  -- proof-setup: allow-public-import

/-!
# Inline `GhostState` join & split entries (`ghostStateJoin`, lane L1e)

Untrusted. Macro-free inline compilation of `.ghostStateJoin` (`ghostPartsT → GhostStT`,
`cost = 16`, `64 ≤ w`), encoding the 12 decomposed fields of `ghostPartsT` directly into a flat
`BitCodec.encode (ghostJoinEval p)` bit-stream blob on the bump heap.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineGhostState

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords natToBits instBitCodecList)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits
  drSenderChainT drRecvChainT ghostPartsT GhostStT boolToParty partyToBool ghostJoinEval
  ghostSplitEval ghostStIo)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.Ratchet (keyToBytesVec32)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some InR)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc condHolds spec_branch)
open Computational.Proofs.WordRAM.RamLib.Control (jumpAfter)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt cellPtr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_straight det_seq det_loop
  det_vac det_ite_true det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (shift_mask_full shift_mask_full_lt
  shift_one_lt and_two_pow_sub_one)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb
  unpackWords_eq_iff_sb memW memW_other sb_memW_lt sb_memW_field memW_inv)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3
  u4 u5 rdCode wrCode rd_det wr_det Keep copyLoop CopyInv copyLoop_det bodyCode stepCode
  det_paramG fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvLoop (fixCode step8Code cbodyCode convLoop
  frameV frameV_lt frameV_testBit_zero frameV_testBit_succ fix_det step8_det)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem
  encode_bv_length encode_bv_getD wordsFor_le_self div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_cons fl_append fl_length
  encode_eq_fl enc8_length wordsFor_eq)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (encode_ofFn_extract)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (flatMap_encode_deframe)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (deframe deframe_length dB)
open Computational.Proofs.WordRAM.DslBitCodecProofs (natToBits_length_le flatMap_pair_length
  encode_nat_length encode_nat_length_le)

local syntax "gsafe" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| gsafe [$ls,*]) =>
    `(tactic| simp +decide only [SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and, and_true, $ls,*])

local syntax "gsimp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| gsimp [$ls,*]) =>
    `(tactic| simp +decide only [execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, $ls,*])

/-! ## 1. Pure `BitCodec` identities & `Nat` nibble spreading -/

theorem encode_boolToParty (b : Bool) : BitCodec.encode (boolToParty b) = [b] := by
  cases b <;> rfl

theorem encode_privateKey_keyToBytesVec32 (priv : BitVec 256) :
    BitCodec.encode (⟨keyToBytesVec32 priv⟩ : PrivateKey) = BitCodec.encode priv := by
  change (keyToBytes32 priv).flatMap BitCodec.encode = BitCodec.encode priv
  have hlen : (keyToBytes32 priv).length = 32 := by unfold keyToBytes32; rw [List.length_ofFn]
  rw [flatMap_encode_deframe, hlen]
  refine List.ext_getElem (by rw [deframe_length, encode_bv_length]) fun i h1 h2 => ?_
  have hi : i < 256 := by rw [deframe_length] at h1; exact h1
  simp only [deframe, dB, List.getElem_ofFn]
  change _ = (List.ofFn fun j : Fin 256 => priv.getLsbD j.val)[i]'h2
  rw [List.getElem_ofFn]
  have hget : (keyToBytes32 priv).getD (i / 8) 0#8 = priv.extractLsb' (8 * (i / 8)) 8 := by
    simp only [keyToBytes32, List.getD_eq_getElem?_getD, List.getElem?_ofFn, show i / 8 < 32 by omega,
      ↓reduceDIte, Option.getD_some]
  rw [hget, BitVec.getLsbD_extractLsb']
  simp [Nat.mod_lt i (by omega : 0 < 8), show 8 * (i / 8) + i % 8 = i by omega]

theorem encodeList_eq_flatMap {α : Type} [BitCodec α] (xs : List α) :
    BitCodec.encode xs = (xs.flatMap fun x => true :: BitCodec.encode x) ++ [false] := by
  change instBitCodecList.encodeList xs = _
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [instBitCodecList.encodeList, List.flatMap_cons, List.cons_append, List.append_assoc, ih]

/-- Bit-spread 4 bits `x < 16` into 8 framed bits `[true, b0, true, b1, true, b2, true, b3]`. -/
@[expose] def spread4 (x : Nat) : Nat :=
  let y := (x ||| (x <<< 2)) &&& 51
  let z := (y ||| (y <<< 1)) &&& 85
  (z <<< 1) ||| 85

private theorem spread4_fin_lt (x : Fin 16) : spread4 x.val < 2 ^ 8 := by revert x; decide
theorem spread4_lt {x : Nat} (hx : x < 16) : spread4 x < 2 ^ 8 := spread4_fin_lt ⟨x, hx⟩

private theorem spread4_list_fin (x : Fin 16) :
    List.ofFn (fun t : Fin 8 => (spread4 x.val).testBit t.val) =
      [true, x.val.testBit 0, true, x.val.testBit 1,
       true, x.val.testBit 2, true, x.val.testBit 3] := by revert x; decide

theorem spread4_list {x : Nat} (hx : x < 16) :
    List.ofFn (fun t : Fin 8 => (spread4 x).testBit t.val) =
      [true, x.testBit 0, true, x.testBit 1, true, x.testBit 2, true, x.testBit 3] :=
  spread4_list_fin ⟨x, hx⟩

/-- Framed `[true, b]` bit pairs of `natToBits n` (without `[false, false]` terminator). -/
@[expose] def natBody (n : Nat) : List Bool := (natToBits n).flatMap fun b => [true, b]

theorem encode_nat_eq_natBody (n : Nat) : BitCodec.encode (α := Nat) n = natBody n ++ [false, false] := rfl
theorem natBody_zero : natBody 0 = [] := by simp [natBody, natToBits]

theorem natToBits_pos {n : Nat} (hn : 1 ≤ n) : natToBits n = n.testBit 0 :: natToBits (n / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [natToBits]; congr 1; rw [Nat.testBit_zero]

theorem natBody_step1 {n : Nat} (hn : 1 ≤ n) : natBody n = [true, n.testBit 0] ++ natBody (n / 2) := by
  unfold natBody; rw [natToBits_pos hn, List.flatMap_cons]

private theorem natBody_step4 {n : Nat} (hn : 16 ≤ n) :
    natBody n = List.ofFn (fun t : Fin 8 => (spread4 (n % 16)).testBit t.val) ++ natBody (n / 16) := by
  have hbit (k : Nat) (hk : k < 4) : (n / 2 ^ k).testBit 0 = (n % 16).testBit k := by
    rw [show n / 2 ^ k = n >>> k by simp [Nat.shiftRight_eq_div_pow], Nat.testBit_shiftRight,
      show (16 : Nat) = 2 ^ 4 by norm_num, Nat.testBit_mod_two_pow]; simp [hk]
  rw [natBody_step1 (by omega), natBody_step1 (by omega), show n / 2 / 2 = n / 4 by omega,
    natBody_step1 (by omega), show n / 4 / 2 = n / 8 by omega,
    natBody_step1 (by omega), show n / 8 / 2 = n / 16 by omega]
  have b0 := hbit 0 (by omega); have b1 := hbit 1 (by omega)
  have b2 := hbit 2 (by omega); have b3 := hbit 3 (by omega)
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one, show (2 : Nat) ^ 2 = 4 from rfl, show (2 : Nat) ^ 3 = 8 from rfl] at b0 b1 b2 b3
  rw [b0, b1, b2, b3, spread4_list (Nat.mod_lt n (by omega))]; rfl

/-- Exact 4-bit iteration count of `while ¬ (n < 16): n := n / 16`. -/
@[expose] def k4 (n : Nat) : Nat := ((natToBits n).length - 1) / 4

theorem natToBits_length_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ (natToBits n).length := by
  rw [natToBits_pos hn, List.length_cons]; omega

private theorem natToBits_length_lt16 {n : Nat} (hn : n < 16) : (natToBits n).length ≤ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [natToBits]
  · have h1 := natToBits_length_le n; unfold bits at h1
    have := Nat.log_lt_of_lt_pow (by omega) (show n < 2 ^ 4 by omega); omega

private theorem k4_lt16 {n : Nat} (hn : n < 16) : k4 n = 0 := by
  unfold k4; have := natToBits_length_lt16 hn; omega

private theorem k4_ge16 {n : Nat} (hn : 16 ≤ n) : k4 n = k4 (n / 16) + 1 := by
  have hl : (natToBits n).length = 4 + (natToBits (n / 16)).length := by
    rw [natToBits_pos (by omega), List.length_cons, natToBits_pos (by omega), List.length_cons,
      show n / 2 / 2 = n / 4 by omega, natToBits_pos (by omega), List.length_cons,
      show n / 4 / 2 = n / 8 by omega, natToBits_pos (by omega), List.length_cons,
      show n / 8 / 2 = n / 16 by omega]; omega
  have hp := natToBits_length_pos (n := n / 16) (by omega)
  unfold k4; rw [hl, show 4 + (natToBits (n / 16)).length - 1 = ((natToBits (n / 16)).length - 1) + 4 by omega,
    Nat.add_div_right _ (by omega)]

private theorem div_pow16_ge16 : ∀ (j n : Nat), j < k4 n → 16 ≤ n / 16 ^ j
  | 0, n, hj => by
    simp only [Nat.pow_zero, Nat.div_one]
    by_contra hlt; have := k4_lt16 (by omega : n < 16); omega
  | j + 1, n, hj => by
    have hn16 : 16 ≤ n := by by_contra hlt; have := k4_lt16 (by omega : n < 16); omega
    rw [k4_ge16 hn16] at hj; rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    exact div_pow16_ge16 j (n / 16) (by omega)

private theorem div_pow16_lt16 (n : Nat) : n / 16 ^ (k4 n) < 16 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_or_ge n 16 with hlt | hge
    · rw [k4_lt16 hlt, Nat.pow_zero, Nat.div_one]; exact hlt
    · rw [k4_ge16 hge, Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact ih (n / 16) (by omega)

theorem div_pow2_pos : ∀ (j m : Nat), j < (natToBits m).length → 1 ≤ m / 2 ^ j
  | 0, m, hj => by
    simp only [Nat.pow_zero, Nat.div_one]
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp [natToBits] at hj
    · exact hpos
  | j + 1, m, hj => by
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp [natToBits] at hj
      · exact hpos
    rw [natToBits_pos hm1, List.length_cons] at hj; rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    exact div_pow2_pos j (m / 2) (by omega)

theorem div_pow2_zero (m : Nat) : m / 2 ^ (natToBits m).length = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp [natToBits]
    · rw [natToBits_pos hpos, List.length_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (m / 2) (by omega)

/-! ## 2. Variable-time loop & shared `DetB` / `execs` / `SmallP` combinators -/

section LoopVar

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}
    {w : Nat} {M : RAMMacros} {p : RAMProgram r}

@[expose] def loopGVar (o e : Nat) (gB : Nat → RAMCfg r → RAMCfg r) :
    Nat → RAMCfg r → RAMCfg r
  | 0, c => goto c e
  | k + 1, c => loopGVar o e gB k (goto (gB k (goto c (o + 1))) o)

@[expose] def loopTimeVar (tB : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (tB k + 2) + loopTimeVar tB k

theorem loopTimeVar_const (c : Nat) : ∀ K, loopTimeVar (fun _ => c) K = K * (c + 2) + 1
  | 0 => by simp [loopTimeVar]
  | K + 1 => by rw [loopTimeVar, loopTimeVar_const c K, Nat.succ_mul]; omega

theorem det_loop_var {o lb : Nat} (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop)
    (tB : Nat → Nat)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, ∃ g, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) g
      (fun _ c' => Inv k c') (tB k))
    (K : Nat) :
    ∃ g, DetB (spec := spec) w M p o (lb + 2) (Inv K) g
      (fun _ c' => Inv 0 c') (loopTimeVar tB K) := by
  classical
  choose gB hgB using hB
  refine ⟨loopGVar o (o + lb + 2) gB K, det_of ?_⟩
  induction K with
  | zero =>
    have h0 := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
      (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv 0 c) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
    have h1 := CodeSpec.widen (lo := o) (hi := o + (lb + 2)) ⟨le_rfl, by omega⟩ h0
      (fun c c' ⟨hc, h0'⟩ h => by rw [h, hcnd0 c hc h0']; simp only [ite_true, goto_pc, InR]; omega)
    refine (h1.mono (fun _ h => h) ?_ (by simp [loopTimeVar])).congr_f ?_
    · rintro c c' ⟨hc, h0'⟩ rfl; rw [hcnd0 c hc h0']; exact ⟨by simp; omega, hInv 0 c _ h0'⟩
    · rintro c ⟨hc, h0'⟩; simp [loopGVar, hcnd0 c hc h0']
  | succ K ih =>
    have hBk : BlockSpec (spec := spec) w M p (o + 1) lb (Inv (K + 1)) (fun _ c' => Inv K c')
        (tB K) (fun c => pure (some (gB K c))) :=
      (hgB K).mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl
    have hC := CodeSpec.seq' (lo := o) (hi := o + (lb + 2)) ⟨by omega, by omega⟩
      (jumpAfter hBk hj (by simp only [InR]; omega)) ih
      (fun c c' _ ⟨h1, c'', h2, h3⟩ => by subst h3; exact ⟨h1, hInv K c'' o h2⟩)
    have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
      (by omega)).mono (Pre' := fun c => c.pc = o ∧ Inv (K + 1) c) (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
    refine ((CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hC ?_).congr_f ?_).mono (fun _ h => h)
      (fun _ _ _ ⟨_, _, _, _, h⟩ => h) (by simp only [loopTimeVar]; omega)
    · rintro c c' ⟨hc, hK⟩ rfl; rw [hcndS K c hc hK]; exact ⟨by simp, hInv _ c _ hK⟩
    · rintro c ⟨hc, hK⟩; simp [loopGVar, hcndS K c hc hK, obind_pure_some]

theorem det_vac_of {o len t : Nat} {P : RAMCfg r → Prop} {Q : RAMCfg r → RAMCfg r → Prop}
    (h : ∀ c, ¬ P c) : ∃ g, DetB (spec := spec) w M p o len P g Q t :=
  ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) o len t id (fun _ _ => True)).mono'
    h (fun c _ hc _ => (h c hc).elim) le_rfl⟩

theorem blockAt_while_parts {o lb : Nat} {cnd : RAMCond r} {body : List (RAMInstr r)}
    (hb : BlockAt p o (.branch cnd (o + lb + 2) :: body ++ [.jump o])) (hlen : body.length = lb) :
    p[o]? = some (.branch cnd (o + lb + 2)) ∧
    p[o + 1 + lb]? = some (.jump o) ∧ BlockAt p (o + 1) body := by
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + lb + 2)] ++ (body ++ [.jump o])) := by
    simpa [List.cons_append] using hb
  have hb'' : BlockAt p o (([RAMInstr.branch cnd (o + lb + 2)] ++ body) ++ [.jump o]) := by
    simpa [List.append_assoc] using hb'
  exact ⟨hb'.left.singleton, by simpa [hlen, Nat.add_comm 1 lb, Nat.add_assoc] using hb''.right.singleton, hb'.right.left⟩

theorem blockAt_ite_parts {o le lt : Nat} {cnd : RAMCond r} {armE armT : List (RAMInstr r)}
    (hb : BlockAt p o (.branch cnd (o + le + 2) :: armE ++ .jump (o + (le + 2 + lt)) :: armT))
    (hle : armE.length = le) :
    p[o]? = some (.branch cnd (o + le + 2)) ∧
    p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))) ∧
    BlockAt p (o + 1) armE ∧ BlockAt p (o + le + 2) armT := by
  have hb1 : BlockAt p o ([RAMInstr.branch cnd (o + le + 2)] ++ (armE ++ (.jump (o + (le + 2 + lt)) :: armT))) := by
    simpa [List.cons_append] using hb
  have hb2 : BlockAt p o (([RAMInstr.branch cnd (o + le + 2)] ++ armE) ++ ([RAMInstr.jump (o + (le + 2 + lt))] ++ armT)) := by
    simpa [List.append_assoc] using hb1
  have hrest := hb2.right
  simp only [List.length_append, List.length_cons, List.length_nil, hle] at hrest
  refine ⟨hb1.left.singleton, by simpa [Nat.add_assoc] using hrest.left.singleton, hb1.right.left, ?_⟩
  have hT := hrest.right
  simpa [show o + (1 + le) + 1 = o + le + 2 by omega] using hT

theorem det_chain {o l1 l2 t1 t2 : Nat} {P Q R : RAMCfg r → Prop}
    {g1 g2 : RAMCfg r → RAMCfg r}
    (h1 : DetB (spec := spec) w M p o l1 P g1 (fun _ c' => Q c') t1)
    (h2 : DetB (spec := spec) w M p (o + l1) l2 Q g2 (fun _ c' => R c') t2)
    (ltot : Nat := l1 + l2) (hl : l1 + l2 = ltot := by omega) :
    DetB (spec := spec) w M p o ltot P (fun c => g2 (g1 c)) (fun _ c' => R c') (t1 + t2) :=
  (DetB.len_eq (det_seq h1 h2 (fun _ _ _ h => h)) hl).mono' (fun _ h => h) (fun _ _ _ h => h.2) le_rfl

theorem det_chain_le {o l1 l2 ltot t1 t2 ttot : Nat} {P Q R : RAMCfg r → Prop}
    {g1 g2 : RAMCfg r → RAMCfg r}
    (h1 : DetB (spec := spec) w M p o l1 P g1 (fun _ c' => Q c') t1)
    (h2 : DetB (spec := spec) w M p (o + l1) l2 Q g2 (fun _ c' => R c') t2)
    (hl : l1 + l2 = ltot := by omega) (ht : t1 + t2 ≤ ttot := by omega) :
    DetB (spec := spec) w M p o ltot P (fun c => g2 (g1 c)) (fun _ c' => R c') ttot :=
  (DetB.len_eq (det_seq h1 h2 (fun _ _ _ h => h)) hl).mono' (fun _ h => h) (fun _ _ _ h => h.2) ht

theorem det_pre {o len t : Nat} {P P' : RAMCfg r → Prop} {Q : RAMCfg r → RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} (h : DetB (spec := spec) w M p o len P g Q t)
    (hp : ∀ c, P' c → P c) :
    DetB (spec := spec) w M p o len P' g Q t :=
  h.mono' hp (fun _ _ _ hq => hq) le_rfl

theorem det_reassoc {o len t : Nat} {P A B C : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    (h : DetB (spec := spec) w M p o len P g (fun _ c' => A c' ∧ B c' ∧ C c') t) :
    DetB (spec := spec) w M p o len P g (fun _ c' => (A c' ∧ B c') ∧ C c') t :=
  h.mono' (fun _ h => h) (fun _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) le_rfl

theorem det_frame_hp {o len t hp : Nat} {P : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {F : (Nat → Nat) → Prop}
    {g : RAMCfg numRegs → RAMCfg numRegs} {p : RAMProgram numRegs}
    (hF : ∀ m m', (∀ x, x < hp + 5 → m' x = m x) → F m → F m')
    (hd : DetB (spec := spec) w M p o len P g
      (fun c c' => Q c c' ∧ ∀ x, x < hp + 5 → c'.data.mem x = c.data.mem x) t) :
    DetB (spec := spec) w M p o len (fun c => P c ∧ F c.data.mem) g
      (fun c c' => Q c c' ∧ F c'.data.mem) t :=
  hd.mono' (fun _ h => h.1) (fun _ _ ⟨_, hFm⟩ ⟨hQ, hm⟩ => ⟨hQ, hF _ _ hm hFm⟩) le_rfl

/-- Computable straight-line register preservation & store-freedom checkers. -/
@[expose] def instrPreserves (keep : Fin numRegs → Bool) : RAMInstr numRegs → Bool
  | .const d _ | .copy d _ | .load d _ | .bin _ d _ _ => !keep d
  | .store _ _ => true
  | _ => false

@[expose] def progPreserves (keep : Fin numRegs → Bool) : List (RAMInstr numRegs) → Bool
  | [] => true
  | i :: cs => instrPreserves keep i && progPreserves keep cs

@[expose] def instrNoStore : RAMInstr numRegs → Bool
  | .const _ _ | .copy _ _ | .load _ _ | .bin _ _ _ _ => true
  | _ => false

@[expose] def progNoStore : List (RAMInstr numRegs) → Bool
  | [] => true
  | i :: cs => instrNoStore i && progNoStore cs

theorem execs_preserves {keep : Fin numRegs → Bool} :
    ∀ (code : List (RAMInstr numRegs)) (c : RAMCfg numRegs),
      progPreserves keep code = true →
      (execs code c).queries = c.queries ∧
      ∀ reg, keep reg = true → (execs code c).data.regs reg = c.data.regs reg
  | [], _, _ => ⟨rfl, fun _ _ => rfl⟩
  | i :: cs, c, h => by
    simp only [progPreserves, Bool.and_eq_true] at h
    have ⟨hq, hr⟩ := execs_preserves cs (exec i c) h.2
    have hstep : (exec i c).queries = c.queries ∧
        ∀ reg, keep reg = true → (exec i c).data.regs reg = c.data.regs reg := by
      cases i with
      | const d v | copy d s | load d a | bin op d a b =>
        simp only [instrPreserves, Bool.not_eq_true'] at h
        refine ⟨rfl, fun reg hreg => ?_⟩
        have hne : reg ≠ d := fun heq => by subst heq; simp [h.1] at hreg
        simp [exec, set_regs, hne]
      | store _ _ => exact ⟨rfl, fun _ _ => rfl⟩
      | _ => simp [instrPreserves] at h
    exact ⟨hq.trans hstep.1, fun reg hreg => (hr reg hreg).trans (hstep.2 reg hreg)⟩

theorem execs_noStore :
    ∀ (code : List (RAMInstr numRegs)) (c : RAMCfg numRegs),
      progNoStore code = true →
      (execs code c).queries = c.queries ∧ (execs code c).data.mem = c.data.mem
  | [], _, _ => ⟨rfl, rfl⟩
  | i :: cs, c, h => by
    simp only [progNoStore, Bool.and_eq_true] at h
    have ⟨hq, hm⟩ := execs_noStore cs (exec i c) h.2
    have hstep : (exec i c).queries = c.queries ∧ (exec i c).data.mem = c.data.mem := by
      cases i with
      | const _ _ | copy _ _ | load _ _ | bin _ _ _ _ => exact ⟨rfl, rfl⟩
      | _ => simp [instrNoStore] at h
    exact ⟨hq.trans hstep.1, hm.trans hstep.2⟩

/-- Computable upper bound on immediate/target fields for zero-wide-bit `SmallP` proofs. -/
@[expose] def maxImm : RAMInstr numRegs → Nat
  | .const _ v => v
  | .jump t => t
  | .branch _ t => t
  | .macro m _ _ _ _ => m
  | _ => 0

@[expose] def maxImmP : List (RAMInstr numRegs) → Nat
  | [] => 0
  | i :: cs => max (maxImm i) (maxImmP cs)

theorem smallP_of_maxImmP {N : Nat} : ∀ cs, maxImmP cs ≤ N → SmallP N cs
  | [], _ => trivial
  | i :: cs, h => by
    simp only [maxImmP, Nat.max_le] at h
    exact ⟨by cases i <;> first | exact h.1 | trivial, smallP_of_maxImmP cs h.2⟩

theorem smallP_le15 {N : Nat} (cs : List (RAMInstr numRegs)) (hN : 15 ≤ N)
    (hk : maxImmP cs ≤ 15 := by decide) : SmallP N cs :=
  smallP_of_maxImmP cs (le_trans hk hN)

theorem smallP_while {N oL oEnd : Nat} {cnd : RAMCond numRegs} {body : List (RAMInstr numRegs)}
    (h1 : oEnd ≤ N) (hB : SmallP N body) (h2 : oL ≤ N) :
    SmallP N (.branch cnd oEnd :: body ++ [.jump oL]) := by
  rw [List.cons_append, SmallP, smallP_append]; exact ⟨h1, hB, h2, trivial⟩

theorem smallP_ite {N oT oEnd : Nat} {cnd : RAMCond numRegs}
    {armE armT : List (RAMInstr numRegs)}
    (h1 : oT ≤ N) (hE : SmallP N armE) (h2 : oEnd ≤ N) (hT : SmallP N armT) :
    SmallP N (.branch cnd oT :: armE ++ .jump oEnd :: armT) := by
  rw [List.cons_append, SmallP, smallP_append]; exact ⟨h1, hE, h2, hT⟩

theorem take_succ_flatMap_g {α β : Type} (f : α → List β) :
    ∀ (l : List α) (j : Nat) (hj : j < l.length),
      (l.take (j + 1)).flatMap f = (l.take j).flatMap f ++ f (l[j]'hj)
  | [], _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by simp
  | _ :: xs, j + 1, hj => by
    simp only [List.take_succ_cons, List.flatMap_cons, List.getElem_cons_succ, List.append_assoc]
    rw [take_succ_flatMap_g f xs j (by simpa using hj)]

theorem take_flatMap_length_le_g {α β : Type} (f : α → List β) (l : List α) (k : Nat) :
    ((l.take k).flatMap f).length ≤ (l.flatMap f).length := by
  conv_rhs => rw [← List.take_append_drop k l, List.flatMap_append, List.length_append]
  omega

theorem loopTimeVar_list_g {α : Type} (l : List α) (f g : α → Nat)
    (hfg : ∀ x, f x + 2 ≤ g x) :
    ∀ K (_hK : K ≤ l.length),
      loopTimeVar (fun k => if h : k + 1 ≤ l.length then f (l[l.length - (k + 1)]'(by omega)) else 0) K ≤
        1 + ((l.drop (l.length - K)).map g).sum
  | 0, _ => by simp [loopTimeVar]
  | k + 1, hk => by
    have hj : l.length - (k + 1) < l.length := by omega
    have hdrop : l.drop (l.length - (k + 1)) = l[l.length - (k + 1)]'hj :: l.drop (l.length - k) := by
      rw [show l.length - k = (l.length - (k + 1)) + 1 by omega]; exact List.drop_eq_getElem_cons hj
    have ih := loopTimeVar_list_g l f g hfg k (by omega)
    have hstep := hfg (l[l.length - (k + 1)]'hj)
    simp only [loopTimeVar, hk, ↓reduceDIte, hdrop, List.map_cons, List.sum_cons]; omega

end LoopVar

/-! ## 3. Incremental bit-stream writer (`AppendSt`) & core emitters -/

section Emitters

/-- Incremental state of a packed bit stream being written at `hp + 5` (leaving `hp .. hp + 3` for
loop scratch and `hp + 4` for the final blob header). -/
@[expose] def AppendSt (w fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
  c.data.regs xD = hp + 5 ∧ c.data.regs xP = bs.length ∧
  (∀ x, x < hp → c.data.mem x = m0 x) ∧
  (∀ i (hi : i < bs.length), sb w c.data.mem (hp + 5) i = bs[i]) ∧
  c.data.mem (hp + 5 + bs.length / w) < 2 ^ (bs.length % w)

theorem appendSt_goto {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c : RAMCfg numRegs} (pc' : Nat) (h : AppendSt w fp hp m0 q0 bs c) :
    AppendSt w fp hp m0 q0 bs (goto c pc') := h

private theorem AppendSt.fp {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c : RAMCfg numRegs} (h : AppendSt w fp hp m0 q0 bs c) : c.data.regs regFp = fp := h.2.1
private theorem AppendSt.hp {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c : RAMCfg numRegs} (h : AppendSt w fp hp m0 q0 bs c) : c.data.regs regHp = hp := h.2.2.1
private theorem AppendSt.low {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c : RAMCfg numRegs} (h : AppendSt w fp hp m0 q0 bs c) : ∀ x, x < hp → c.data.mem x = m0 x :=
  h.2.2.2.2.2.2.2.2.1

private def isAppReg (r : Fin numRegs) : Bool :=
  r == regFp || r == regHp || r == xW || r == xMask || r == xB || r == xD || r == xP

private theorem isAppReg_lt11 : ∀ r : Fin numRegs, isAppReg r = true → r.val < 11 := by decide

private theorem appendSt_of_regs_mem {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c c' : RAMCfg numRegs} (h : AppendSt w fp hp m0 q0 bs c)
    (hq : c'.queries = c.queries)
    (hr : ∀ r, isAppReg r = true → c'.data.regs r = c.data.regs r)
    (hm : ∀ a, a < hp ∨ hp + 5 ≤ a → c'.data.mem a = c.data.mem a) :
    AppendSt w fp hp m0 q0 bs c' := by
  obtain ⟨hq0, hF, hH, hW, hM, hB, hD, hP, hlow, hbits, hinv⟩ := h
  refine ⟨hq.trans hq0, (hr regFp (by decide)).trans hF, (hr regHp (by decide)).trans hH,
    (hr xW (by decide)).trans hW, (hr xMask (by decide)).trans hM,
    (hr xB (by decide)).trans hB, (hr xD (by decide)).trans hD, (hr xP (by decide)).trans hP,
    fun x hx => (hm x (Or.inl hx)).trans (hlow x hx),
    fun i hi => by unfold sb; rw [hm _ (Or.inr (Nat.le_add_right _ _))]; exact hbits i hi,
    by rw [hm _ (Or.inr (Nat.le_add_right _ _))]; exact hinv⟩

private theorem appendSt_of_keep {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c c' : RAMCfg numRegs} {rExcl : Fin numRegs}
    (h : AppendSt w fp hp m0 q0 bs c) (hq : c'.queries = c.queries)
    (hm : c'.data.mem = c.data.mem) (hex : isAppReg rExcl = false)
    (hk : ∀ i : Fin numRegs, i.val < 11 → i ≠ rExcl → c'.data.regs i = c.data.regs i) :
    AppendSt w fp hp m0 q0 bs c' :=
  appendSt_of_regs_mem h hq
    (fun r hr => hk r (isAppReg_lt11 r hr) (fun heq => by subst heq; simp [hex] at hr))
    (fun a _ => by rw [hm])

private theorem appendSt_noStore {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c : RAMCfg numRegs} {code : List (RAMInstr numRegs)} (h : AppendSt w fp hp m0 q0 bs c)
    (hpr : progPreserves isAppReg code = true) (hns : progNoStore code = true) :
    AppendSt w fp hp m0 q0 bs (execs code c) :=
  appendSt_of_regs_mem h (execs_preserves code c hpr).1 (execs_preserves code c hpr).2
    (fun a _ => by rw [(execs_noStore code c hns).2])

private theorem appendSt_scr {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c : RAMCfg numRegs} {code : List (RAMInstr numRegs)} (h : AppendSt w fp hp m0 q0 bs c)
    (hpr : progPreserves isAppReg code = true)
    (hm : ∀ a, a < hp ∨ hp + 5 ≤ a → (execs code c).data.mem a = c.data.mem a) :
    AppendSt w fp hp m0 q0 bs (execs code c) :=
  appendSt_of_regs_mem h (execs_preserves code c hpr).1 (execs_preserves code c hpr).2 hm

/-- Stream setup (13 instructions, 0 wide bits). -/
@[expose] def appendSetupCode (w : Nat) : List (RAMInstr numRegs) :=
  [.const u1 5, .bin .add xD regHp u1, .const xP 0, .store xD xP, .const u1 1, .const xW w,
   .bin .sub xMask xW u1, .bin .shiftLeft u2 u1 xMask, .bin .sub xMask u2 u1,
   .bin .add xMask u2 xMask, .const xB 9, .bin .shiftLeft xB u1 xB, .bin .sub xB xB u1]

/-- Stream finisher (12 instructions, 0 wide bits). -/
@[expose] def appendFinCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 4, .bin .add u2 regHp u1, .store u2 xP, .const u1 1, .bin .sub u3 xP u1,
   .bin .div u3 u3 xW, .const u4 dst, .bin .add u4 regFp u4, .store u4 u2,
   .const u1 6, .bin .add regHp regHp u1, .bin .add regHp regHp u3]

/-- Append `k`-bit field in `u3` (`1 ≤ k ≤ 9`) and step `xP += k` (16 instructions). -/
@[expose] def emitFieldCode (k : Nat) : List (RAMInstr numRegs) :=
  wrCode ++ [.const u5 k, .bin .add xP xP u5]

@[expose] def emitFalseCode : List (RAMInstr numRegs) := .const u3 0 :: emitFieldCode 1
@[expose] def emitTrueCode  : List (RAMInstr numRegs) := .const u3 1 :: emitFieldCode 1
@[expose] def emitZero2Code : List (RAMInstr numRegs) := .const u3 0 :: emitFieldCode 2

@[simp] theorem appendSetupCode_length (w : Nat) : (appendSetupCode w).length = 13 := rfl
@[simp] theorem appendFinCode_length (dst : Nat) : (appendFinCode dst).length = 12 := rfl
@[simp] theorem emitFieldCode_length (k : Nat) : (emitFieldCode k).length = 16 := rfl
@[simp] theorem emitFalseCode_length : emitFalseCode.length = 17 := rfl
@[simp] theorem emitTrueCode_length  : emitTrueCode.length = 17 := rfl
@[simp] theorem emitZero2Code_length : emitZero2Code.length = 17 := rfl

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem det_app_noStore {o : Nat} (code : List (RAMInstr numRegs)) (len : Nat)
    (hb : BlockAt p o code) (w fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool)
    {P Q : RAMCfg numRegs → Prop}
    (hsafe : ∀ c, AppendSt w fp hp m0 q0 bs c → P c → SafeAll w code c)
    (hpost : ∀ c, AppendSt w fp hp m0 q0 bs c → P c → Q (execs code c))
    (hlen : code.length = len := by rfl)
    (hpr : progPreserves isAppReg code = true := by rfl)
    (hns : progNoStore code = true := by rfl) :
    DetB (spec := spec) w M p o len
      (fun c => AppendSt w fp hp m0 q0 bs c ∧ P c) (execs code)
      (fun _ c' => AppendSt w fp hp m0 q0 bs c' ∧ Q c') len :=
  (DetB.len_eq ((det_straight (spec := spec) (w := w) (M := M) (p := p) code o hb).mono'
    (fun c ⟨hA, hP⟩ => hsafe c hA hP)
    (fun c _ ⟨hA, hP⟩ _ => ⟨appendSt_noStore hA hpr hns, hpost c hA hP⟩) (by omega)) hlen)

private theorem det_app_scr {o : Nat} (code : List (RAMInstr numRegs)) (len : Nat)
    (hb : BlockAt p o code) (w fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool)
    {P Q : RAMCfg numRegs → Prop}
    (hsafe : ∀ c, AppendSt w fp hp m0 q0 bs c → P c → SafeAll w code c)
    (hm : ∀ c, AppendSt w fp hp m0 q0 bs c → P c →
      ∀ a, a < hp ∨ hp + 5 ≤ a → (execs code c).data.mem a = c.data.mem a)
    (hpost : ∀ c, AppendSt w fp hp m0 q0 bs c → P c → Q (execs code c))
    (hlen : code.length = len := by rfl)
    (hpr : progPreserves isAppReg code = true := by rfl) :
    DetB (spec := spec) w M p o len
      (fun c => AppendSt w fp hp m0 q0 bs c ∧ P c) (execs code)
      (fun _ c' => AppendSt w fp hp m0 q0 bs c' ∧ Q c') len :=
  (DetB.len_eq ((det_straight (spec := spec) (w := w) (M := M) (p := p) code o hb).mono'
    (fun c ⟨hA, hP⟩ => hsafe c hA hP)
    (fun c _ ⟨hA, hP⟩ _ => ⟨appendSt_scr hA hpr (hm c hA hP), hpost c hA hP⟩) (by omega)) hlen)

set_option linter.unusedSimpArgs false in
private theorem appendSetup_det (o : Nat) (hb : BlockAt p o (appendSetupCode w)) (fp hp : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (hw : 16 ≤ w) (hfh : Fits w (hp + 5)) :
    DetB (spec := spec) w M p o 13
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0)
      (execs (appendSetupCode w)) (fun _ c' => AppendSt w fp hp m0 q0 [] c') 13 := by
  have hw1 : 1 ≤ w := by omega
  have hwfit : Fits w w := Nat.lt_two_pow_self
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (appendSetupCode w) o hb).mono'
    (fun c ⟨_, _, hH, _⟩ => by
      gsafe [appendSetupCode, hH]
      exact ⟨fits_two_pow_le hw (by norm_num), hfh, fits_two_pow_le hw (by norm_num),
        fits_two_pow_le hw (by norm_num), hwfit, fits_mono hwfit (Nat.sub_le _ _),
        shift_one_lt (by omega), fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _),
        shift_mask_full_lt hw1, fits_two_pow_le hw (by norm_num),
        fits_two_pow_le hw (by decide), fits_two_pow_le hw (by decide)⟩)
    (fun c _ ⟨hq, hF, hH, hm⟩ _ => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals gsimp [appendSetupCode, hH, hF, hm, execs_queries, hq, List.length_nil]
      · exact shift_mask_full hw1
      · intro x hx; rw [ite_eq_right (by omega)]
      · intro i hi; omega
      · simp) le_rfl

set_option linter.unusedSimpArgs false in
private theorem appendFin_det (o dst : Nat) (hb : BlockAt p o (appendFinCode dst)) (fp hp hb_base : Nat)
    (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool) (hw : 16 ≤ w) (hL : 1 ≤ bs.length)
    (hfL : Fits w bs.length) (hfd : Fits w (fp + dst)) (hbh : hb_base ≤ hp)
    (hfp_lt : fp + dst < hp) (hfh : Fits w (hp + 6 + (bs.length - 1) / w)) :
    DetB (spec := spec) w M p o 12 (AppendSt w fp hp m0 q0 bs) (execs (appendFinCode dst))
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp + 5 + wordsFor w bs.length ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        0 < hp + 4 ∧ Fits w bs.length ∧
        BlobAt w c'.data.mem hb_base (c'.data.regs regHp) (hp + 4) bs ∧
        c'.data.mem (fp + dst) = hp + 4) 12 := by
  have hw0 : 0 < w := by omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (appendFinCode dst) o hb).mono'
    (fun c ⟨_, hF, hH, hW, _, _, _, hP, _, _, _⟩ => by
      gsafe [appendFinCode, hH, hF, hW, hP]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh (le_trans (by omega) (Nat.le_add_right _ _)),
        fits_two_pow_le hw (by norm_num), fits_mono hfL (Nat.sub_le _ _),
        fits_mono hfL (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)),
        fits_mono hfd (by omega), hfd, fits_two_pow_le hw (by norm_num),
        fits_mono hfh (Nat.le_add_right _ _), hfh⟩)
    (fun c _ ⟨hq, hF, hH, hW, _, _, _, hP, hlow, hbits, _⟩ _ => by
      have hhp : (execs (appendFinCode dst) c).data.regs regHp = hp + 5 + wordsFor w bs.length := by
        gsimp [appendFinCode, hH, hW, hP]; rw [wordsFor_eq hw0 hL]; generalize (bs.length - 1) / w = q; omega
      refine ⟨by simp [execs_queries, hq], by gsimp [appendFinCode, hF], hhp,
        fun a ha hne => by gsimp [appendFinCode, hH, hF]; rw [ite_eq_right hne, ite_eq_right (by omega)]; exact hlow a ha,
        by omega, hfL, ⟨by gsimp [appendFinCode, hH, hF, hP]; rw [ite_eq_right (by omega)], by omega,
          by rw [hhp], ?_⟩, by gsimp [appendFinCode, hH, hF]⟩
      rw [unpackWords_eq_iff_sb hw0]; intro i hi; unfold sb
      gsimp [appendFinCode, hH, hF]
      rw [ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le hfp_lt (by generalize i / w = q; omega))),
        ite_eq_right (by generalize i / w = q; omega)]
      exact hbits i hi) le_rfl

set_option linter.unusedSimpArgs false in
theorem emitField_det (o k : Nat) (hb : BlockAt p o (emitFieldCode k))
    (fp hp g : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs chunk : List Bool)
    (hw : 16 ≤ w) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (hg : g < 2 ^ k)
    (hchunk_len : chunk.length = k)
    (hchunk_bits : ∀ t (ht : t < k), g.testBit t = chunk[t]'(by omega))
    (hfP : Fits w (bs.length + k)) (hfd : Fits w (hp + 5 + bs.length / w + 1)) :
    DetB (spec := spec) w M p o 16
      (fun c => AppendSt w fp hp m0 q0 bs c ∧ c.data.regs u3 = g)
      (fun c => execs [.const u5 k, .bin .add xP xP u5] (execs wrCode c))
      (fun c c' => AppendSt w fp hp m0 q0 (bs ++ chunk) c' ∧
        (∀ x, x < hp + 5 → c'.data.mem x = c.data.mem x) ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i))
      16 := by
  have hw0 : 0 < w := by omega
  have hg9 : g < 2 ^ 9 := lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) hk9)
  have hbW : BlockAt p o wrCode := hb.left
  have hbS : BlockAt p (o + 14) [.const u5 k, .bin .add xP xP u5] := by simpa [emitFieldCode] using hb.right
  refine det_paramG _ (fun c => c.data.mem)
    (fun m c => (AppendSt w fp hp m0 q0 bs c ∧ c.data.regs u3 = g) ∧ c.data.mem = m) _ _
    (fun c hc => ⟨hc, rfl⟩) fun m => ?_
  have hW := (wr_det (spec := spec) (M := M) o hbW (hp + 5) bs.length g hw hg9 hfd
    (fits_mono hfP (by omega))).mono'
    (Pre' := fun c => (AppendSt w fp hp m0 q0 bs c ∧ c.data.regs u3 = g) ∧ c.data.mem = m)
    (Q' := fun c c' => (c'.queries = c.queries ∧ c'.data.mem = memW w m (hp + 5) bs.length g ∧
      Keep c c') ∧ AppendSt w fp hp m0 q0 bs c ∧ c.data.mem = m)
    (fun c ⟨⟨⟨_, _, _, hW', _, _, hD', hP', _, _, hinv⟩, hu3⟩, _⟩ => ⟨hW', hD', hP', hu3, hinv⟩)
    (fun c _ hc ⟨hq, hmem, hkeep⟩ => ⟨⟨hq, by rw [hmem, hc.2], hkeep⟩, hc.1.1, hc.2⟩) le_rfl
  have hS : DetB (spec := spec) w M p (o + 14) 2 (fun c => c.data.regs xP = bs.length)
      (execs [.const u5 k, .bin .add xP xP u5])
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xP = bs.length + k ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i) 2 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u5 k, .bin .add xP xP u5] (o + 14) hbS).mono'
      (fun c hP => by gsafe [hP]; exact ⟨fits_two_pow_le hw (by omega), hfP⟩)
      (fun c _ hP _ => ⟨by simp [execs_queries], rfl, by gsimp [hP], fun i hi hne => by
        have h15 : i ≠ u5 := fun h => by subst h; simp at hi
        gsimp [hne, h15]⟩) le_rfl
  refine (det_seq hW hS (fun c _ _ hq => by rw [hq.1.2.2 xP (by decide)]; exact hq.2.1.2.2.2.2.2.2.2.1)).mono'
    (fun _ h => h) (fun c _ _ ⟨⟨⟨hq1, hmem1, hkeep1⟩, hApp, hm⟩, ⟨hq2, hmem2, hP2, hkeep2⟩⟩ _ => ?_) le_rfl
  obtain ⟨hq0, hF, hH, hW', hM', hB', hD', hP', hlow, hbits, hinv⟩ := hApp
  have hregs : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP →
      (execs [.const u5 k, .bin .add xP xP u5] (execs wrCode c)).data.regs i = c.data.regs i :=
    fun i hi hne => by rw [hkeep2 i hi hne, hkeep1 i hi]
  have hmem_eq : (execs [.const u5 k, .bin .add xP xP u5] (execs wrCode c)).data.mem = memW w m (hp + 5) bs.length g := by
    rw [hmem2, hmem1]
  have hinv_m : m (hp + 5 + bs.length / w) < 2 ^ (bs.length % w) := hm ▸ hinv
  have hlt5 : ∀ x, x < hp + 5 → memW w m (hp + 5) bs.length g x = m x := fun x hx =>
    memW_other _ _ _ _ _ (by generalize bs.length / w = q; omega) (by generalize bs.length / w = q; omega)
  refine ⟨⟨by rw [hq2, hq1, hq0], (hregs regFp (by decide) (by decide)).trans hF,
    (hregs regHp (by decide) (by decide)).trans hH, (hregs xW (by decide) (by decide)).trans hW',
    (hregs xMask (by decide) (by decide)).trans hM', (hregs xB (by decide) (by decide)).trans hB',
    (hregs xD (by decide) (by decide)).trans hD', by rw [hP2, List.length_append, hchunk_len],
    fun x hx => by rw [hmem_eq, hlt5 x (by omega), ← hm]; exact hlow x hx, fun i hi => ?_,
    by rw [hmem_eq, List.length_append, hchunk_len]; exact memW_inv hw0 m (hp + 5) bs.length g k (by omega) hg hinv_m⟩,
    fun x hx => by rw [hmem_eq, hlt5 x hx, hm], hregs⟩
  rw [hmem_eq]
  by_cases hlt : i < bs.length
  · rw [sb_memW_lt hw0 _ _ _ _ _ hlt, ← hm, hbits i hlt, List.getElem_append_left hlt]
  · obtain ⟨t, rfl⟩ : ∃ t, i = bs.length + t := ⟨i - bs.length, by omega⟩
    have ht : t < k := by rw [List.length_append, hchunk_len] at hi; omega
    rw [sb_memW_field hw0 _ _ _ _ _ (by omega) hinv_m, hchunk_bits t ht, List.getElem_append_right (by omega)]; simp

private theorem emitConstField_det (o g k : Nat) (hb : BlockAt p o (.const u3 g :: emitFieldCode k))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs chunk : List Bool)
    (hw : 16 ≤ w) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (hg : g < 2 ^ k)
    (hchunk_len : chunk.length = k)
    (hchunk_bits : ∀ t (ht : t < k), g.testBit t = chunk[t]'(by omega))
    (hfP : Fits w (bs.length + k)) (hfd : Fits w (hp + 5 + bs.length / w + 1)) :
    ∃ gF, DetB (spec := spec) w M p o 17 (AppendSt w fp hp m0 q0 bs) gF
      (fun c c' => AppendSt w fp hp m0 q0 (bs ++ chunk) c' ∧
        (∀ x, x < hp + 5 → c'.data.mem x = c.data.mem x) ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i)) 17 := by
  have hb0 : BlockAt p o [.const u3 g] := hb.left (b₁ := [_]) (b₂ := emitFieldCode k)
  have hb1 : BlockAt p (o + 1) (emitFieldCode k) := by
    simpa using hb.right (b₁ := [RAMInstr.const u3 g]) (b₂ := emitFieldCode k)
  have hg16 : g < 2 ^ 16 := lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hC : DetB (spec := spec) w M p o 1 (AppendSt w fp hp m0 q0 bs) (execs [.const u3 g])
      (fun c c' => (AppendSt w fp hp m0 q0 bs c' ∧ c'.data.regs u3 = g) ∧
        c'.data.mem = c.data.mem ∧ Keep c c') 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u3 g] o hb0).mono'
      (fun _ _ => ⟨fits_two_pow_le hw hg16, trivial⟩)
      (fun c _ hApp _ => ⟨⟨appendSt_noStore hApp rfl rfl, by gsimp []⟩, rfl,
        fun i hi => by have h13 : i ≠ u3 := fun h => by subst h; simp at hi
                       gsimp [h13]⟩) le_rfl
  have hE := emitField_det (spec := spec) (M := M) (o + 1) k hb1 fp hp g m0 q0 bs chunk hw
    hk1 hk9 hg hchunk_len hchunk_bits hfP hfd
  refine ⟨_, (det_seq hC hE (fun _ _ _ hq => hq.1)).mono' (fun _ h => h)
    (fun _ _ _ ⟨⟨_, hm1, hk1'⟩, hApp', hm2, hk2'⟩ =>
      ⟨hApp', fun x hx => by rw [hm2 x hx, hm1], fun i hi hne => by rw [hk2' i hi hne, hk1' i hi]⟩) le_rfl⟩

private theorem emitFalse_det (o : Nat) (hb : BlockAt p o emitFalseCode)
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool) (hw : 16 ≤ w)
    (hfP : Fits w (bs.length + 1)) (hfd : Fits w (hp + 5 + bs.length / w + 1)) :
    ∃ gF, DetB (spec := spec) w M p o 17 (AppendSt w fp hp m0 q0 bs) gF
      (fun c c' => AppendSt w fp hp m0 q0 (bs ++ [false]) c' ∧
        (∀ x, x < hp + 5 → c'.data.mem x = c.data.mem x) ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i)) 17 :=
  emitConstField_det o 0 1 hb fp hp m0 q0 bs [false] hw le_rfl (by omega) (by norm_num) rfl
    (fun t ht => by obtain rfl : t = 0 := (by omega); rfl) hfP hfd

private theorem emitTrue_det (o : Nat) (hb : BlockAt p o emitTrueCode)
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool) (hw : 16 ≤ w)
    (hfP : Fits w (bs.length + 1)) (hfd : Fits w (hp + 5 + bs.length / w + 1)) :
    ∃ gF, DetB (spec := spec) w M p o 17 (AppendSt w fp hp m0 q0 bs) gF
      (fun c c' => AppendSt w fp hp m0 q0 (bs ++ [true]) c' ∧
        (∀ x, x < hp + 5 → c'.data.mem x = c.data.mem x) ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i)) 17 :=
  emitConstField_det o 1 1 hb fp hp m0 q0 bs [true] hw le_rfl (by omega) (by norm_num) rfl
    (fun t ht => by obtain rfl : t = 0 := (by omega); rfl) hfP hfd

private theorem emitZero2_det (o : Nat) (hb : BlockAt p o emitZero2Code)
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool) (hw : 16 ≤ w)
    (hfP : Fits w (bs.length + 2)) (hfd : Fits w (hp + 5 + bs.length / w + 1)) :
    ∃ gF, DetB (spec := spec) w M p o 17 (AppendSt w fp hp m0 q0 bs) gF
      (fun c c' => AppendSt w fp hp m0 q0 (bs ++ [false, false]) c' ∧
        (∀ x, x < hp + 5 → c'.data.mem x = c.data.mem x) ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i)) 17 :=
  emitConstField_det o 0 2 hb fp hp m0 q0 bs [false, false] hw (by omega) (by omega) (by norm_num)
    rfl (fun t ht => by rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> rfl) hfP hfd

/-! ## 4. Loop emitters (`rawSegLoop`, `convSegLoop`, `emitBytesCode`, `emitNatCode`) -/

@[expose] def mask8Code : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .shiftRight u5 xB u4, .bin .and u3 u3 u5]
@[expose] def stepS8Code : List (RAMInstr numRegs) := [.const u5 8, .bin .add xS xS u5]
@[expose] def rawBodyCode : List (RAMInstr numRegs) :=
  rdCode ++ mask8Code ++ emitFieldCode 8 ++ stepS8Code
@[expose] def rawSegLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 42) :: rawBodyCode ++ [.jump oL]

@[expose] def emitRawBlobCode (shift o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .add xA u1 u4, .const xS 0, .const u5 shift, .bin .shiftLeft xE u4 u5] ++
    rawSegLoop (o + 5)

@[expose] def convBodyCode : List (RAMInstr numRegs) :=
  rdCode ++ fixCode ++ emitFieldCode 9 ++ stepS8Code
@[expose] def convSegLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 44) :: convBodyCode ++ [.jump oL]

@[expose] def emitFramedBv256Code (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .add xA u1 u4, .const xS 0, .const u5 8, .bin .shiftLeft xE u4 u5] ++
    convSegLoop (o + 5) ++ emitFalseCode

@[expose] def emitBytesCode (o : Nat) : List (RAMInstr numRegs) :=
  [.load u2 u1, .const u4 1, .bin .sub xE u2 u4, .bin .add xA u1 u4, .const xS 0] ++
    copyLoop (o + 5) ++ emitFalseCode

@[expose] def natSetupCode : List (RAMInstr numRegs) :=
  [.const xA 3, .const u4 4, .bin .shiftLeft u5 xA u4, .bin .or xA u5 xA,
   .const xS 5, .bin .shiftLeft u5 xS u4, .bin .or xS u5 xS,
   .const u5 1, .bin .shiftLeft xE u5 u4]

@[expose] def nat4StepCode : List (RAMInstr numRegs) :=
  [.const u4 15, .bin .and u3 xF u4,
   .const u4 2, .bin .shiftLeft u5 u3 u4, .bin .or u3 u3 u5, .bin .and u3 u3 xA,
   .const u4 1, .bin .shiftLeft u5 u3 u4, .bin .or u3 u3 u5, .bin .and u3 u3 xS,
   .bin .shiftLeft u3 u3 u4, .bin .or u3 u3 xS, .const u4 4, .bin .shiftRight xF xF u4]

@[expose] def nat4BodyCode : List (RAMInstr numRegs) := nat4StepCode ++ emitFieldCode 8
@[expose] def nat4Loop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.lt xF xE) (oL + 32) :: nat4BodyCode ++ [.jump oL]

@[expose] def nat1StepCode : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .and u3 xF u4, .bin .shiftLeft u3 u3 u4, .bin .or u3 u3 u4,
   .bin .shiftRight xF xF u4]

@[expose] def nat1BodyCode : List (RAMInstr numRegs) := nat1StepCode ++ emitFieldCode 2
@[expose] def nat1Loop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xF xE) (oL + 23) :: nat1BodyCode ++ [.jump oL]

@[expose] def emitNatCode (o : Nat) : List (RAMInstr numRegs) :=
  natSetupCode ++ nat4Loop (o + 9) ++ [.const xE 0] ++ nat1Loop (o + 42) ++ emitZero2Code

@[simp] theorem mask8Code_length : mask8Code.length = 3 := rfl
@[simp] theorem stepS8Code_length : stepS8Code.length = 2 := rfl
@[simp] theorem rawBodyCode_length : rawBodyCode.length = 40 := rfl
@[simp] theorem rawSegLoop_length (oL : Nat) : (rawSegLoop oL).length = 42 := rfl
theorem emitRawBlobCode_length (shift o : Nat) : (emitRawBlobCode shift o).length = 47 := by simp [emitRawBlobCode]
theorem convBodyCode_length : convBodyCode.length = 42 := rfl
theorem convSegLoop_length (oL : Nat) : (convSegLoop oL).length = 44 := rfl
theorem emitFramedBv256Code_length (o : Nat) : (emitFramedBv256Code o).length = 66 := by
  simp [emitFramedBv256Code, convSegLoop_length]
theorem emitBytesCode_length (o : Nat) : (emitBytesCode o).length = 60 := by simp [emitBytesCode]
@[simp] theorem natSetupCode_length : natSetupCode.length = 9 := rfl
@[simp] theorem nat4StepCode_length : nat4StepCode.length = 14 := rfl
@[simp] theorem nat4BodyCode_length : nat4BodyCode.length = 30 := rfl
@[simp] theorem nat4Loop_length (oL : Nat) : (nat4Loop oL).length = 32 := rfl
@[simp] theorem nat1StepCode_length : nat1StepCode.length = 5 := rfl
@[simp] theorem nat1BodyCode_length : nat1BodyCode.length = 21 := rfl
@[simp] theorem nat1Loop_length (oL : Nat) : (nat1Loop oL).length = 23 := rfl
@[simp] theorem emitNatCode_length (o : Nat) : (emitNatCode o).length = 82 := by simp [emitNatCode]

set_option linter.unusedSimpArgs false in
private theorem mask8_det (o : Nat) (hb : BlockAt p o mask8Code) (g : Nat) (hw : 16 ≤ w) :
    DetB (spec := spec) w M p o 3 (fun c => c.data.regs xB = 511 ∧ c.data.regs u3 = g)
      (execs mask8Code) (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = g &&& 255) 3 := by
  have e255 : (511 : Nat) >>> 1 = 255 := by decide
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) mask8Code o hb).mono'
    (fun c ⟨hB, h3⟩ => by
      gsafe [mask8Code, hB, h3, e255]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num),
        fits_two_pow_le hw (have : g &&& 255 ≤ 255 := Nat.and_le_right; by omega)⟩)
    (fun c _ ⟨hB, h3⟩ _ => ⟨by simp [execs_queries], rfl, fun i hi => by
      have h13 : i ≠ u3 := fun h => by subst h; simp at hi
      have h14 : i ≠ u4 := fun h => by subst h; simp at hi
      have h15 : i ≠ u5 := fun h => by subst h; simp at hi
      gsimp [mask8Code, h13, h14, h15], by gsimp [mask8Code, hB, h3, e255]⟩) le_rfl

set_option linter.unusedSimpArgs false in
private theorem stepS8_det (o : Nat) (hb : BlockAt p o stepS8Code) (S : Nat) (hw : 16 ≤ w)
    (hfS : Fits w (S + 8)) :
    DetB (spec := spec) w M p o 2 (fun c => c.data.regs xS = S) (execs stepS8Code)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xS = S + 8 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c'.data.regs i = c.data.regs i) 2 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) stepS8Code o hb).mono'
    (fun c hS => by gsafe [stepS8Code, hS]; exact ⟨fits_two_pow_le hw (by norm_num), hfS⟩)
    (fun c _ hS _ => ⟨by simp [execs_queries], rfl, by gsimp [stepS8Code, hS], fun i hi hne => by
      have h15 : i ≠ u5 := fun h => by subst h; simp at hi
      gsimp [stepS8Code, hne, h15]⟩) le_rfl

/-- Unified parametric segment-loop driver covering both `rawSegLoop` (`k=8`) and `convSegLoop` (`k=9`). -/
private theorem segLoop_det {oL lbT kF N fp hp a q0 : Nat} {m0 m_init : Nat → Nat}
    {bs0 : List Bool} {cT : List (RAMInstr numRegs)} {seg : Nat → List Bool}
    {valF : Nat → Nat}
    (hb : BlockAt p oL (.branch (.eq xS xE) (oL + (19 + lbT + 16 + 2) + 2) ::
      (rdCode ++ cT ++ emitFieldCode kF ++ stepS8Code) ++ [.jump oL]))
    (hlT : cT.length = lbT) (hw : 16 ≤ w) (hk1 : 1 ≤ kF) (hk9 : kF ≤ 9)
    (hsrc_hp : a + wordsFor w (8 * N) ≤ hp) (hfS0 : Fits w (8 * N))
    (hfP0 : Fits w (bs0.length + kF * N))
    (hfd : Fits w (hp + 5 + (bs0.length + kF * N) / w + 1))
    (hseg_len : ∀ j ≤ N, (seg j).length = kF * j)
    (hT : ∀ (m : Nat → Nat) (j : Nat), j < N → (∀ x, x < hp → m x = m0 x) →
      let g := rdVal w (m (a + (8 * j) / w)) (m (a + (8 * j) / w + 1)) ((8 * j) % w) 9
      DetB (spec := spec) w M p (oL + 1 + 19) lbT
        (fun c => c.data.regs xB = 511 ∧ c.data.regs u3 = g) (execs cT)
        (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
          c'.data.regs u3 = valF g) lbT ∧
      valF g < 2 ^ kF ∧
      ∃ chunk : List Bool, ∃ hcl : chunk.length = kF, seg (j + 1) = seg j ++ chunk ∧
        ∀ t (ht : t < kF), (valF g).testBit t = chunk[t]'(hcl ▸ ht)) :
    let Inv (k : Nat) (c : RAMCfg numRegs) : Prop :=
      k ≤ N ∧ AppendSt w fp hp m0 q0 (bs0 ++ seg (N - k)) c ∧
      c.data.regs xA = a ∧ c.data.regs xS = 8 * (N - k) ∧ c.data.regs xE = 8 * N ∧
      (∀ x, x < hp + 5 → c.data.mem x = m_init x)
    ∃ g, DetB (spec := spec) w M p oL (19 + lbT + 16 + 2 + 2) (Inv N) g
      (fun _ c' => Inv 0 c') (N * (19 + lbT + 16 + 2 + 2) + 1) := by
  intro Inv
  have hw0 : 0 < w := by omega
  obtain ⟨hbr, hj, hbody⟩ := blockAt_while_parts hb (by simp [hlT]; omega)
  have hbR : BlockAt p (oL + 1) rdCode := hbody.left.left.left
  have hbT : BlockAt p (oL + 1 + 19) cT := by simpa using hbody.left.left.right
  have hbE : BlockAt p (oL + 1 + (19 + lbT)) (emitFieldCode kF) := by simpa [hlT, Nat.add_assoc] using hbody.left.right
  have hbS : BlockAt p (oL + 1 + (19 + lbT + 16)) stepS8Code := by simpa [hlT, Nat.add_assoc] using hbody.right
  have hB : ∀ k, ∃ gB, DetB (spec := spec) w M p (oL + 1) (19 + lbT + 16 + 2)
      (Inv (k + 1)) gB (fun _ c' => Inv k c') (19 + lbT + 16 + 2) := fun k => by
    by_cases hk : k + 1 ≤ N
    swap; · exact det_vac_of fun _ hc => hk hc.1
    refine det_param _ (fun c => c.data.mem) (fun m c => Inv (k + 1) c ∧ c.data.mem = m) _
      (fun c hc => ⟨hc, rfl⟩) fun m => ?_
    by_cases hlow_ok : ∀ x, x < hp → m x = m0 x
    swap; · exact det_vac_of fun _ ⟨⟨_, hA, _⟩, hm⟩ => hlow_ok fun x hx => hm ▸ hA.low x hx
    let j := N - (k + 1); let S := 8 * j; let bs_cur := bs0 ++ seg j
    let g := rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9
    have hj_lt : j < N := by omega
    have hdiv_lt : S / w < wordsFor w (8 * N) := div_lt_wordsFor hw0 (by omega)
    have hbs_len : bs_cur.length = bs0.length + kF * j := by simp [bs_cur, hseg_len j (by omega)]
    have ⟨hTd, hvlt, chunk, hclen, hsegS, hcbits⟩ := hT m j hj_lt hlow_ok
    have hR := (rd_det (spec := spec) (M := M) (oL + 1) hbR a S hw
      (fits_mono hfd (by generalize (bs0.length + kF * N) / w = q; omega))
      (fits_mono hfS0 (by omega))).mono'
      (Pre' := fun c => Inv (k + 1) c ∧ c.data.mem = m)
      (Q' := fun c c' => (c'.queries = c.queries ∧ c'.data.mem = m ∧ Keep c c' ∧ c'.data.regs u3 = g) ∧
        Inv (k + 1) c ∧ c.data.mem = m)
      (fun _ ⟨⟨_, hA, hAr, hSr, _, _⟩, _⟩ => ⟨hA.2.2.2.1, hA.2.2.2.2.1, hAr, hSr, hA.2.2.2.2.2.1⟩)
      (fun _ _ hc ⟨hq, hm1, hk1', hu3⟩ => ⟨⟨hq, by rw [hm1, hc.2], hk1', by rw [hu3, hc.2]⟩, hc.1, hc.2⟩) le_rfl
    have hRT := det_seq hR hTd fun _ _ _ ⟨⟨_, _, hk1', hu3⟩, ⟨_, hA, _⟩, _⟩ =>
      ⟨by rw [hk1' xB (by decide)]; exact hA.2.2.2.2.2.1, hu3⟩
    have hkj : kF * j + kF ≤ kF * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left kF (by omega)
    have hE := emitField_det (spec := spec) (M := M) (oL + 1 + (19 + lbT)) kF hbE fp hp (valF g)
      m0 q0 bs_cur chunk hw hk1 hk9 hvlt hclen hcbits (fits_mono hfP0 (by omega))
      (fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show bs_cur.length ≤ bs0.length + kF * N by omega); omega))
    have hRTE := det_seq hRT hE fun c _ _ ⟨⟨⟨hq1, hm1, hk1', _⟩, ⟨_, hA, _⟩, hcm⟩, ⟨hq2, hm2, hk2, hu3⟩⟩ =>
      ⟨appendSt_of_keep hA (hq2.trans hq1) (by rw [hm2, hm1, hcm]) (rExcl := xF) (by decide)
        (fun i hi _ => by rw [hk2 i hi, hk1' i hi]), hu3⟩
    have hS := stepS8_det (spec := spec) (M := M) (oL + 1 + (19 + lbT + 16)) hbS S hw (fits_mono hfS0 (by omega))
    refine ⟨_, (det_seq hRTE hS fun _ _ _ ⟨⟨⟨⟨_, _, hk1', _⟩, ⟨_, _, _, hSr, _⟩, _⟩, ⟨_, _, hk2, _⟩⟩, _, _, hk3⟩ => by
      rw [hk3 xS (by decide) (by decide), hk2 xS (by decide), hk1' xS (by decide)]; exact hSr).mono'
      (fun _ h => h) (fun c _ ⟨⟨_, _, hAr, _, hEr, hminit⟩, hm⟩
        ⟨⟨⟨⟨⟨_, hm1, hk1', _⟩, _, _⟩, ⟨_, hm2, hk2, _⟩⟩, ⟨hA', hm3, hk3⟩⟩, ⟨hq4, hm4, hS4, hk4⟩⟩ _ => ?_) le_rfl⟩
    have hNmk : N - k = j + 1 := by omega
    refine ⟨by omega, ?_, by rw [hk4 xA (by decide) (by decide), hk3 xA (by decide) (by decide), hk2 xA (by decide), hk1' xA (by decide)]; exact hAr,
      by rw [hS4]; omega,
      by rw [hk4 xE (by decide) (by decide), hk3 xE (by decide) (by decide), hk2 xE (by decide), hk1' xE (by decide)]; exact hEr,
      fun x hx => by rw [hm4, hm3 x hx, hm2, hm1, ← hm]; exact hminit x hx⟩
    rw [hNmk, hsegS, ← List.append_assoc]
    exact appendSt_of_keep hA' hq4 hm4 (rExcl := xS) (by decide) hk4
  obtain ⟨gL, hgL⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.eq xS xE)
    Inv (fun _ => 19 + lbT + 16 + 2) hbr hj
    (fun k c pc' hI => ⟨hI.1, appendSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ _ ⟨_, _, _, hS, hE, _⟩ => by simp [condHolds, hS, hE])
    (fun _ _ _ ⟨hk, _, _, hS, hE, _⟩ => by simp [condHolds, hS, hE]; omega) hB N
  exact ⟨gL, hgL.mono' (fun _ h => h) (fun _ _ _ h => h) (by rw [loopTimeVar_const])⟩

set_option linter.unusedSimpArgs false in
private theorem emitRawBlob_det (shift o : Nat) (hb : BlockAt p o (emitRawBlobCode shift o))
    (fp hp hb_base ptr N : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 blob_bs : List Bool)
    (hw : 16 ≤ w) (hshift : shift ≤ 8) (h8N : 1 <<< shift = 8 * N)
    (hblob_len : blob_bs.length = 8 * N) (hblob : BlobAt w m0 hb_base hp ptr blob_bs)
    (hfP0 : Fits w (bs0.length + 8 * N)) (hfd : Fits w (hp + 5 + (bs0.length + 8 * N) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 47
      (fun c => AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u1 = ptr) g
      (fun c c' => AppendSt w fp hp m0 q0 (bs0 ++ blob_bs) c' ∧
        (∀ x, x < hp + 5 → c'.data.mem x = c.data.mem x)) (N * 42 + 6) := by
  have hw0 : 0 < w := by omega
  let pre : List (RAMInstr numRegs) :=
    [.const u4 1, .bin .add xA u1 u4, .const xS 0, .const u5 shift, .bin .shiftLeft xE u4 u5]
  have hbLoop : BlockAt p (o + 5) (rawSegLoop (o + 5)) := by simpa [emitRawBlobCode, pre] using hb.right
  have hsb_blob : ∀ i (hi : i < 8 * N), sb w m0 (ptr + 1) i = blob_bs[i]'(by omega) := by
    have h1 := (unpackWords_eq_iff_sb hw0 m0 (ptr + 1) blob_bs).mp (hblob_len ▸ hblob.2.2.2)
    exact fun i hi => h1 i (by omega)
  refine det_param _ (fun c => c.data.mem)
    (fun m_init c => (AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u1 = ptr) ∧ c.data.mem = m_init) _
    (fun c hc => ⟨hc, rfl⟩) fun m_init => ?_
  have hptr_hp : ptr + 1 ≤ hp := by have := hblob.2.2.1; omega
  have hf8N : Fits w (8 * N) := fits_mono hfP0 (by omega)
  obtain ⟨gL, hgL⟩ := segLoop_det (spec := spec) (M := M) (oL := o + 5) (lbT := 3) (kF := 8)
    (N := N) (fp := fp) (hp := hp) (a := ptr + 1) (q0 := q0) (m0 := m0) (m_init := m_init)
    (bs0 := bs0) (cT := mask8Code) (seg := fun j => blob_bs.take (8 * j)) (valF := fun g => g &&& 255)
    (by simpa [rawSegLoop, rawBodyCode] using hbLoop) rfl hw (by omega) (by omega)
    (hblob_len ▸ hblob.2.2.1) hf8N hfP0 hfd (fun j hj => by simp [List.length_take, hblob_len]; omega)
    (fun m j hj hlow => by
      have hg8 : rdVal w (m (ptr + 1 + 8 * j / w)) (m (ptr + 1 + 8 * j / w + 1)) (8 * j % w) 9 &&& 255 < 2 ^ 8 := by
        rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, and_two_pow_sub_one]; exact Nat.mod_lt _ (by norm_num)
      have hbM : BlockAt p (o + 5 + 1 + 19) mask8Code := by
        have hbL' : BlockAt p (o + 5) (.branch (.eq xS xE) (o + 5 + 40 + 2) :: rawBodyCode ++ [.jump (o + 5)]) := by
          simpa [rawSegLoop] using hbLoop
        simpa [rawBodyCode] using (blockAt_while_parts hbL' rfl).2.2.left.left.right
      refine ⟨mask8_det (o + 5 + 1 + 19) hbM _ hw,
        hg8, (blob_bs.drop (8 * j)).take 8, by simp [List.length_take, List.length_drop, hblob_len]; omega,
        by rw [show 8 * (j + 1) = 8 * j + 8 by omega, List.take_add], fun t ht => ?_⟩
      rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      simp only [ht, decide_true, Bool.and_true]
      rw [rdVal_sb hw0 m (ptr + 1) (8 * j) 9 t (by omega) (by omega)]
      have hdiv2 : (8 * j + t) / w < wordsFor w (8 * N) := div_lt_wordsFor hw0 (by omega)
      have hsrc := hblob_len ▸ hblob.2.2.1
      unfold sb; rw [hlow _ (by omega), ← sb, hsb_blob (8 * j + t) (by omega)]
      simp [List.getElem_take, List.getElem_drop])
  have hPre := (det_straight (spec := spec) (w := w) (M := M) (p := p) pre o hb.left).mono'
    (Pre' := fun c => (AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u1 = ptr) ∧ c.data.mem = m_init)
    (Q' := fun _ c' => N ≤ N ∧ AppendSt w fp hp m0 q0 (bs0 ++ blob_bs.take (8 * (N - N))) c' ∧
      c'.data.regs xA = ptr + 1 ∧ c'.data.regs xS = 8 * (N - N) ∧ c'.data.regs xE = 8 * N ∧
      (∀ x, x < hp + 5 → c'.data.mem x = m_init x))
    (fun c ⟨⟨_, hu1⟩, _⟩ => by
      gsafe [pre, hu1, h8N]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfd (by generalize (bs0.length + 8 * N) / w = q; omega),
        fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by omega), hf8N⟩)
    (fun c _ ⟨⟨hApp, hu1⟩, hm⟩ _ => ⟨le_rfl, by simpa using appendSt_noStore hApp rfl rfl,
      by gsimp [pre, hu1], by gsimp [pre, Nat.sub_self], by gsimp [pre, h8N], fun _ _ => by gsimp [pre, hm]⟩) le_rfl
  have hpre_len : pre.length = 5 := rfl
  refine ⟨_, (det_seq (DetB.len_eq hPre hpre_len) hgL (fun _ _ _ hq => hq)).mono' (fun _ h => h)
    (fun _ _ _ ⟨_, _, hA', _, _, _, hminit⟩ hcm => ?_) (by omega)⟩
  rw [Nat.sub_zero, ← hblob_len, List.take_length] at hA'
  exact ⟨hA', fun x hx => by rw [hminit x hx, hcm]⟩

set_option linter.unusedSimpArgs false in
private theorem emitFramedBv256_det (o : Nat) (hb : BlockAt p o (emitFramedBv256Code o))
    (fp hp hb_base ptr : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 : List Bool) (sd : BitVec 256)
    (hw : 16 ≤ w) (hblob : BlobAt w m0 hb_base hp ptr (BitCodec.encode sd))
    (hfP0 : Fits w (bs0.length + 289)) (hfd : Fits w (hp + 5 + (bs0.length + 289) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 66
      (fun c => AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u1 = ptr) g
      (fun c c' => AppendSt w fp hp m0 q0 (bs0 ++ BitCodec.encode (keyToBytes32 sd)) c' ∧
        (∀ x, x < hp + 5 → c'.data.mem x = c.data.mem x)) 1431 := by
  have hw0 : 0 < w := by omega
  let pre : List (RAMInstr numRegs) :=
    [.const u4 1, .bin .add xA u1 u4, .const xS 0, .const u5 8, .bin .shiftLeft xE u4 u5]
  have hbLoop : BlockAt p (o + 5) (convSegLoop (o + 5)) := by simpa [emitFramedBv256Code, pre] using hb.left.right
  have hbFalse : BlockAt p (o + 5 + 44) emitFalseCode := by
    simpa [emitFramedBv256Code, pre, convSegLoop_length] using hb.right
  have hsd_len : (BitCodec.encode sd).length = 256 := encode_bv_length sd
  have hkb_len : (keyToBytes32 sd).length = 32 := by unfold keyToBytes32; rw [List.length_ofFn]
  have hsb_sd : ∀ i (hi : i < 256), sb w m0 (ptr + 1) i = sd.getLsbD i := by
    have h1 := (unpackWords_eq_iff_sb hw0 m0 (ptr + 1) (BitCodec.encode sd)).mp hblob.2.2.2
    intro i hi; rw [h1 i (by omega)]
    change (List.ofFn fun j : Fin 256 => sd.getLsbD j.val)[i]'(by rw [List.length_ofFn]; omega) = _
    rw [List.getElem_ofFn]
  refine det_param _ (fun c => c.data.mem)
    (fun m_init c => (AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u1 = ptr) ∧ c.data.mem = m_init) _
    (fun c hc => ⟨hc, rfl⟩) fun m_init => ?_
  have hptr_hp : ptr + 1 ≤ hp := by have := hblob.2.2.1; omega
  have hfd288 : Fits w (hp + 5 + (bs0.length + 288) / w + 1) :=
    fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show bs0.length + 288 ≤ bs0.length + 289 by omega); omega)
  obtain ⟨gL, hgL⟩ := segLoop_det (spec := spec) (M := M) (oL := o + 5) (lbT := 5) (kF := 9)
    (N := 32) (fp := fp) (hp := hp) (a := ptr + 1) (q0 := q0) (m0 := m0) (m_init := m_init)
    (bs0 := bs0) (cT := fixCode) (seg := fun j => fl ((keyToBytes32 sd).take j)) (valF := frameV)
    (by simpa [convSegLoop, convBodyCode] using hbLoop) rfl hw (by omega) (by omega)
    (by simpa [hsd_len] using hblob.2.2.1) (fits_two_pow_le hw (by decide)) (fits_mono hfP0 (by omega)) hfd288
    (fun j hj => by simp [fl_length, List.length_take, hkb_len]; omega)
    (fun m j hj hlow => by
      let bj := (keyToBytes32 sd)[j]'(by omega)
      have hbF : BlockAt p (o + 5 + 1 + 19) fixCode := by
        have hbL' : BlockAt p (o + 5) (.branch (.eq xS xE) (o + 5 + 42 + 2) :: convBodyCode ++ [.jump (o + 5)]) := by
          simpa [convSegLoop] using hbLoop
        simpa [convBodyCode] using (blockAt_while_parts hbL' rfl).2.2.left.left.right
      refine ⟨fix_det (o + 5 + 1 + 19) hbF _ hw,
        frameV_lt _, true :: BitCodec.encode bj, by simp, by
          rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hkb_len]; omega), Option.toList_some, fl_append]; simp [fl, bj],
        fun t ht => ?_⟩
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · simpa using frameV_testBit_zero _
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        rw [frameV_testBit_succ _ t' (by omega), rdVal_sb hw0 m (ptr + 1) (8 * j) 9 t' (by omega) (by omega)]
        have hdiv2 : (8 * j + t') / w < wordsFor w 256 := div_lt_wordsFor hw0 (by omega)
        have hsrc := hsd_len ▸ hblob.2.2.1
        unfold sb; rw [hlow _ (by omega), ← sb, hsb_sd (8 * j + t') (by omega)]
        simp only [List.getElem_cons_succ, bj, keyToBytes32, List.getElem_ofFn]
        change _ = (List.ofFn fun u : Fin 8 => (sd.extractLsb' (8 * j) 8).getLsbD u.val)[t']'(by rw [List.length_ofFn]; omega)
        rw [List.getElem_ofFn, BitVec.getLsbD_extractLsb']; simp [show t' < 8 by omega])
  have hPre := (det_straight (spec := spec) (w := w) (M := M) (p := p) pre o hb.left.left).mono'
    (Pre' := fun c => (AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u1 = ptr) ∧ c.data.mem = m_init)
    (Q' := fun _ c' => 32 ≤ 32 ∧ AppendSt w fp hp m0 q0 (bs0 ++ fl ((keyToBytes32 sd).take (32 - 32))) c' ∧
      c'.data.regs xA = ptr + 1 ∧ c'.data.regs xS = 8 * (32 - 32) ∧ c'.data.regs xE = 256 ∧
      (∀ x, x < hp + 5 → c'.data.mem x = m_init x))
    (fun c ⟨⟨_, hu1⟩, _⟩ => by
      gsafe [pre, hu1]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfd (by generalize (bs0.length + 289) / w = q; omega),
        fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by decide)⟩)
    (fun c _ ⟨⟨hApp, hu1⟩, hm⟩ _ => ⟨le_rfl, by simpa [fl] using appendSt_noStore hApp (by decide) (by decide),
      by gsimp [pre, hu1], by gsimp [pre], by gsimp [pre], fun _ _ => by gsimp [pre, hm]⟩) le_rfl
  have hfl_len : (bs0 ++ fl (keyToBytes32 sd)).length = bs0.length + 288 := by rw [List.length_append, fl_length, hkb_len]
  obtain ⟨gF, hgF⟩ := emitFalse_det (spec := spec) (M := M) (o + 5 + 44) hbFalse fp hp m0 q0
    (bs0 ++ fl (keyToBytes32 sd)) hw (by rw [hfl_len]; exact hfP0) (by rw [hfl_len]; exact hfd288)
  have hpre_len : pre.length = 5 := rfl
  have hAll := det_seq (det_seq (DetB.len_eq hPre hpre_len) hgL (fun _ _ _ hq => hq)) hgF fun _ _ _ ⟨_, _, hA', _⟩ => by
    rw [Nat.sub_zero, ← hkb_len, List.take_length] at hA'; exact hA'
  refine ⟨_, hAll.mono' (fun _ h => h) (fun _ _ _ ⟨⟨_, _, _, _, _, _, hminit⟩, hA'', hmF, _⟩ hcm => ?_) (by omega)⟩
  rw [List.append_assoc, ← encode_eq_fl] at hA''
  exact ⟨hA'', fun x hx => by rw [hmF x hx, hminit x hx, hcm]⟩

set_option linter.unusedSimpArgs false in
private theorem emitBytes_det (o : Nat) (hb : BlockAt p o (emitBytesCode o))
    (fp hp hb_base ptr : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 : List Bool) (xs : List (BitVec 8))
    (hw : 16 ≤ w) (hblob : BlobAt w m0 hb_base hp ptr (BitCodec.encode xs))
    (hfP0 : Fits w (bs0.length + (9 * xs.length + 1)))
    (hfd : Fits w (hp + 5 + (bs0.length + (9 * xs.length + 1)) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 60
      (fun c => AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u1 = ptr) g
      (fun c c' => AppendSt w fp hp m0 q0 (bs0 ++ BitCodec.encode xs) c' ∧
        (∀ x, x < hp + 5 → c'.data.mem x = c.data.mem x)) (xs.length * 38 + 23) := by
  have hw0 : 0 < w := by omega
  let pre : List (RAMInstr numRegs) := [.load u2 u1, .const u4 1, .bin .sub xE u2 u4, .bin .add xA u1 u4, .const xS 0]
  have hbLoop : BlockAt p (o + 5) (copyLoop (o + 5)) := by simpa [emitBytesCode, pre] using hb.left.right
  have hbFalse : BlockAt p (o + 5 + 38) emitFalseCode := by simpa [emitBytesCode, pre] using hb.right
  have hxs_enc : BitCodec.encode xs = fl xs ++ [false] := encode_eq_fl xs
  have hxs_len : (BitCodec.encode xs).length = 9 * xs.length + 1 := by rw [hxs_enc, List.length_append, fl_length]; rfl
  have hsb_xs : ∀ t (ht : t < 9 * xs.length), sb w m0 (ptr + 1) t = (fl xs)[t]'(by rw [fl_length]; exact ht) := by
    have h1 := (unpackWords_eq_iff_sb hw0 m0 (ptr + 1) (BitCodec.encode xs)).mp hblob.2.2.2
    intro t ht; rw [h1 t (by rw [hxs_len]; omega)]; simp only [hxs_enc]; rw [List.getElem_append_left (by rw [fl_length]; exact ht)]
  refine det_param _ (fun c => c)
    (fun c0 c => (AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u1 = ptr) ∧ c = c0) _
    (fun c hc => ⟨hc, rfl⟩) fun c0 => ?_
  by_cases hlow_ok : ∀ x, x < hp → c0.data.mem x = m0 x
  swap; · exact det_vac_of fun _ ⟨⟨hA, _⟩, hc0⟩ => hlow_ok fun x hx => hc0 ▸ hA.low x hx
  have hptr_hp : ptr + 1 + wordsFor w (9 * xs.length + 1) ≤ hp := hxs_len ▸ hblob.2.2.1
  have hf9N : Fits w (9 * xs.length + 1) := fits_mono hfP0 (by omega)
  have hPre : DetB (spec := spec) w M p o 5
      (fun c => (AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u1 = ptr) ∧ c = c0) (execs pre)
      (fun _ c' => CopyInv w (ptr + 1) (hp + 5) 0 bs0.length xs.length c0.data.mem (execs pre c0).data.regs q0 xs.length c') 5 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) pre o hb.left.left).mono'
      (fun c ⟨⟨_, hu1⟩, hc0⟩ => by
        have hm_ptr : c.data.mem ptr = 9 * xs.length + 1 := by rw [hc0, hlow_ok ptr (by omega), hblob.1, hxs_len]
        gsafe [pre, hu1, hm_ptr]
        exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hf9N (by omega),
          fits_mono hfd (by generalize (bs0.length + (9 * xs.length + 1)) / w = q; omega),
          fits_two_pow_le hw (by norm_num)⟩)
      (fun c _ ⟨⟨hApp, hu1⟩, hc0⟩ _ => by
        subst hc0; obtain ⟨hq0', _, _, hW', hM', hB', hD', hP', _, _, hinv⟩ := hApp
        have hm_ptr : c.data.mem ptr = 9 * xs.length + 1 := by rw [hlow_ok ptr (by omega), hblob.1, hxs_len]
        refine ⟨le_rfl, by simp [pre, execs_queries, hq0'], by gsimp [pre, hW'], by gsimp [pre, hM'],
          by gsimp [pre, hu1], by gsimp [pre, hD'], by gsimp [pre, hu1, hm_ptr]; omega,
          by gsimp [pre, hB'], by gsimp [pre, Nat.sub_self], by gsimp [pre, hP', Nat.sub_self, Nat.mul_zero, Nat.add_zero], fun _ _ _ _ => rfl,
          fun _ _ => by gsimp [pre], fun _ _ => by unfold sb; gsimp [pre], fun _ ht => by simp at ht,
          by gsimp [pre, Nat.sub_self]; exact hinv⟩) le_rfl
  have hfd_loop : Fits w (hp + 5 + (bs0.length + 9 * xs.length) / w + 1) :=
    fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show bs0.length + 9 * xs.length ≤ bs0.length + (9 * xs.length + 1) by omega); omega)
  have hfa_loop : Fits w ((ptr + 1) + (0 + 9 * xs.length) / w + 1) := by
    have hle := div_lt_wordsFor hw0 (show 9 * xs.length < 9 * xs.length + 1 by omega)
    simp only [Nat.zero_add]; exact fits_mono hfd (by generalize (bs0.length + (9 * xs.length + 1)) / w = q1; generalize (9 * xs.length) / w = q2 at hle ⊢; omega)
  obtain ⟨gL, hgL⟩ := copyLoop_det (spec := spec) (M := M) (o + 5) hbLoop (ptr + 1) (hp + 5) 0
    bs0.length xs.length c0.data.mem (execs pre c0).data.regs q0 hw (fits_mono hf9N (by omega)) hfa_loop
    (fits_mono hfP0 (by omega)) hfd_loop (fun i hi => by have := div_lt_wordsFor hw0 (show i < 9 * xs.length + 1 by omega); omega)
  have hfl_len : (bs0 ++ fl xs).length = bs0.length + 9 * xs.length := by rw [List.length_append, fl_length]
  obtain ⟨gF, hgF⟩ := emitFalse_det (spec := spec) (M := M) (o + 5 + 38) hbFalse fp hp m0 q0
    (bs0 ++ fl xs) hw (by rw [hfl_len]; exact hfP0) (by rw [hfl_len]; exact hfd_loop)
  have hAll := det_seq (det_seq hPre hgL (fun _ _ _ hq => hq)) hgF fun c _ ⟨⟨hApp0, _⟩, hc0⟩ ⟨_, hC⟩ => by
    subst hc0; obtain ⟨_, hq0', hW', hM', _, hD', _, hB', _, hP', hrs, hlowC, hpreC, hcopyC, hinvC⟩ := hC
    refine ⟨hq0', by rw [hrs regFp (by decide) (by decide) (by decide)]; gsimp [pre, hApp0.2.1],
      by rw [hrs regHp (by decide) (by decide) (by decide)]; gsimp [pre, hApp0.2.2.1],
      hW', hM', hB', hD', by rw [hfl_len]; simpa using hP',
      fun x hx => by rw [hlowC x (by omega), hlow_ok x hx], fun i hi => ?_, by rw [hfl_len]; simpa using hinvC⟩
    by_cases hlt : i < bs0.length
    · rw [hpreC i hlt, hApp0.2.2.2.2.2.2.2.2.2.1 i hlt, List.getElem_append_left hlt]
    · obtain ⟨t, rfl⟩ : ∃ t, i = bs0.length + t := ⟨i - bs0.length, by omega⟩
      have ht : t < 9 * xs.length := by rw [hfl_len] at hi; omega
      have hdiv := div_lt_wordsFor hw0 (show t < 9 * xs.length + 1 by omega)
      rw [hcopyC t (by omega), Nat.zero_add]; unfold sb
      rw [hlow_ok _ (by omega), ← sb, hsb_xs t ht, List.getElem_append_right (by omega)]; simp
  refine ⟨_, hAll.mono' (fun _ h => h) (fun _ _ _ ⟨⟨_, hC⟩, hAppF, hmF, _⟩ hc0 => ?_) (by omega)⟩
  subst hc0; rw [List.append_assoc, ← hxs_enc] at hAppF
  exact ⟨hAppF, fun x hx => by rw [hmF x hx, hC.2.2.2.2.2.2.2.2.2.2.2.1 x hx]⟩

@[expose] def Nat4Inv (w fp hp n0 : Nat) (m0 m_init : Nat → Nat) (q0 : Nat)
    (bs0 : List Bool) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ k4 n0 ∧
  let n_cur := n0 / 16 ^ (k4 n0 - k)
  (∃ bs_cur, AppendSt w fp hp m0 q0 bs_cur c ∧ bs_cur ++ natBody n_cur = bs0 ++ natBody n0) ∧
  c.data.regs xA = 51 ∧ c.data.regs xS = 85 ∧ c.data.regs xE = 16 ∧ c.data.regs xF = n_cur ∧
  (∀ x, x < hp + 5 → c.data.mem x = m_init x)

@[expose] def Nat1Inv (w fp hp m_nat : Nat) (m0 m_init : Nat → Nat) (q0 : Nat)
    (target : List Bool) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ (natToBits m_nat).length ∧
  let n_cur := m_nat / 2 ^ ((natToBits m_nat).length - k)
  (∃ bs_cur, AppendSt w fp hp m0 q0 bs_cur c ∧ bs_cur ++ natBody n_cur = target) ∧
  c.data.regs xE = 0 ∧ c.data.regs xF = n_cur ∧
  (∀ x, x < hp + 5 → c.data.mem x = m_init x)

set_option linter.unusedSimpArgs false in
private theorem nat4Step_det (o : Nat) (hb : BlockAt p o nat4StepCode) (n : Nat) (hw : 16 ≤ w) (hfn : Fits w n) :
    DetB (spec := spec) w M p o 14 (fun c => c.data.regs xA = 51 ∧ c.data.regs xS = 85 ∧ c.data.regs xF = n)
      (execs nat4StepCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = spread4 (n % 16) ∧ c'.data.regs xF = n / 16 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xF → c'.data.regs i = c.data.regs i) 14 := by
  have hx16 : n &&& 15 = n % 16 := by rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, and_two_pow_sub_one]; rfl
  have hxlt : n % 16 < 16 := Nat.mod_lt _ (by omega)
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) nat4StepCode o hb).mono'
    (fun c ⟨hA, hS, hF⟩ => by
      have hy : ((n % 16) ||| ((n % 16) <<< 2)) < 2 ^ 8 :=
        Nat.or_lt_two_pow (n := 8) (by omega) (by rw [Nat.shiftLeft_eq]; omega)
      have hy51 : (((n % 16) ||| ((n % 16) <<< 2)) &&& 51) ≤ 51 := Nat.and_le_right
      have hz : ((((n % 16) ||| ((n % 16) <<< 2)) &&& 51) ||| ((((n % 16) ||| ((n % 16) <<< 2)) &&& 51) <<< 1)) < 2 ^ 8 :=
        Nat.or_lt_two_pow (n := 8) (by omega) (by rw [Nat.shiftLeft_eq]; omega)
      have hz85 : (((((n % 16) ||| ((n % 16) <<< 2)) &&& 51) ||| ((((n % 16) ||| ((n % 16) <<< 2)) &&& 51) <<< 1)) &&& 85) ≤ 85 := Nat.and_le_right
      have hw1 : ((((((n % 16) ||| ((n % 16) <<< 2)) &&& 51) ||| ((((n % 16) ||| ((n % 16) <<< 2)) &&& 51) <<< 1)) &&& 85) <<< 1) < 2 ^ 8 := by
        rw [Nat.shiftLeft_eq]; omega
      have hw2 : (((((((n % 16) ||| ((n % 16) <<< 2)) &&& 51) ||| ((((n % 16) ||| ((n % 16) <<< 2)) &&& 51) <<< 1)) &&& 85) <<< 1) ||| 85) < 2 ^ 8 :=
        Nat.or_lt_two_pow (n := 8) hw1 (by norm_num)
      gsafe [nat4StepCode, hA, hS, hF, hx16]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by omega), fits_two_pow_le hw (by norm_num),
        fits_two_pow_le hw (by rw [Nat.shiftLeft_eq]; omega), fits_two_pow_le hw (by omega), fits_two_pow_le hw (by omega),
        fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by rw [Nat.shiftLeft_eq]; omega),
        fits_two_pow_le hw (by omega), fits_two_pow_le hw (by omega), fits_two_pow_le hw (by omega),
        fits_two_pow_le hw (by omega), fits_two_pow_le hw (by norm_num),
        fits_mono hfn (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _)⟩)
    (fun c _ ⟨hA, hS, hF⟩ _ => ⟨by simp [execs_queries], rfl, by gsimp [nat4StepCode, hA, hS, hF, hx16, spread4],
      by gsimp [nat4StepCode, hF, Nat.shiftRight_eq_div_pow], fun i hi hne => by
        have h13 : i ≠ u3 := fun h => by subst h; simp at hi
        have h14 : i ≠ u4 := fun h => by subst h; simp at hi
        have h15 : i ≠ u5 := fun h => by subst h; simp at hi
        gsimp [nat4StepCode, hne, h13, h14, h15]⟩) le_rfl

set_option linter.unusedSimpArgs false in
private theorem nat1Step_det (o : Nat) (hb : BlockAt p o nat1StepCode) (n : Nat) (hw : 16 ≤ w) (hfn : Fits w n) :
    DetB (spec := spec) w M p o 5 (fun c => c.data.regs xF = n) (execs nat1StepCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = (((n &&& 1) <<< 1) ||| 1) ∧ c'.data.regs xF = n / 2 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xF → c'.data.regs i = c.data.regs i) 5 := by
  have hb1 : n &&& 1 ≤ 1 := Nat.and_le_right
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) nat1StepCode o hb).mono'
    (fun c hF => by
      have hs : (n &&& 1) <<< 1 < 2 ^ 2 := by rw [Nat.shiftLeft_eq]; omega
      have hor : ((n &&& 1) <<< 1) ||| 1 < 2 ^ 2 := Nat.or_lt_two_pow (n := 2) hs (by norm_num)
      gsafe [nat1StepCode, hF]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by omega), fits_two_pow_le hw (by omega),
        fits_two_pow_le hw (by omega), fits_mono hfn (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _)⟩)
    (fun c _ hF _ => ⟨by simp [execs_queries], rfl, by gsimp [nat1StepCode, hF],
      by gsimp [nat1StepCode, hF, Nat.shiftRight_eq_div_pow], fun i hi hne => by
        have h13 : i ≠ u3 := fun h => by subst h; simp at hi
        have h14 : i ≠ u4 := fun h => by subst h; simp at hi
        gsimp [nat1StepCode, hne, h13, h14]⟩) le_rfl

private theorem prefix_eq_of_append {α : Type} {a b c : List α} (hl : a.length = b.length)
    (heq : a ++ c = b ++ c) : a = b := by
  have := congrArg (List.take b.length) heq; rwa [List.take_left' hl, List.take_left] at this

set_option linter.unusedSimpArgs false in
private theorem emitNat_det (o : Nat) (hb : BlockAt p o (emitNatCode o))
    (fp hp n0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 : List Bool)
    (hw : 16 ≤ w) (hfn0 : Fits w n0)
    (hfP0 : Fits w (bs0.length + (BitCodec.encode n0).length))
    (hfd : Fits w (hp + 5 + (bs0.length + (BitCodec.encode n0).length) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 82
      (fun c => AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs xF = n0) g
      (fun c c' => AppendSt w fp hp m0 q0 (bs0 ++ BitCodec.encode n0) c' ∧
        (∀ x, x < hp + 5 → c'.data.mem x = c.data.mem x)) (8 * bits n0 + 125) := by
  have hbL4 : BlockAt p (o + 9) (nat4Loop (o + 9)) := by simpa [emitNatCode] using hb.left.left.left.right
  have hbE0 : BlockAt p (o + 41) [.const xE 0] := by simpa [emitNatCode] using hb.left.left.right
  have hbL1 : BlockAt p (o + 42) (nat1Loop (o + 42)) := by simpa [emitNatCode] using hb.left.right
  have hbZ2 : BlockAt p (o + 65) emitZero2Code := by simpa [emitNatCode] using hb.right
  refine det_param _ (fun c => c.data.mem)
    (fun m_init c => (AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs xF = n0) ∧ c.data.mem = m_init) _
    (fun c hc => ⟨hc, rfl⟩) fun m_init => ?_
  have hSet : DetB (spec := spec) w M p o 9
      (fun c => (AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs xF = n0) ∧ c.data.mem = m_init)
      (execs natSetupCode) (fun _ c' => Nat4Inv w fp hp n0 m0 m_init q0 bs0 (k4 n0) c') 9 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) natSetupCode o hb.left.left.left.left).mono'
      (fun _ _ => by gsafe [natSetupCode]; exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num),
        fits_two_pow_le hw (by decide), fits_two_pow_le hw (by decide), fits_two_pow_le hw (by norm_num),
        fits_two_pow_le hw (by decide), fits_two_pow_le hw (by decide), fits_two_pow_le hw (by norm_num),
        fits_two_pow_le hw (by decide)⟩)
      (fun c _ ⟨⟨hApp, hFn0⟩, hm⟩ _ => ⟨le_rfl, ⟨bs0, appendSt_noStore hApp (by decide) (by decide), by simp⟩,
        by gsimp [natSetupCode], by gsimp [natSetupCode], by gsimp [natSetupCode],
        by gsimp [natSetupCode, hFn0, Nat.sub_self, Nat.pow_zero, Nat.div_one],
        fun _ _ => by gsimp [natSetupCode, hm]⟩) le_rfl
  obtain ⟨hbr4, hj4, hbody4⟩ := blockAt_while_parts (by simpa [nat4Loop] using hbL4) (nat4BodyCode_length)
  have hB4 : ∀ k, ∃ gB, DetB (spec := spec) w M p (o + 10) 30
      (Nat4Inv w fp hp n0 m0 m_init q0 bs0 (k + 1)) gB (fun _ c' => Nat4Inv w fp hp n0 m0 m_init q0 bs0 k c') 30 := fun k => by
    by_cases hk : k + 1 ≤ k4 n0
    swap; · exact det_vac_of fun _ hc => hk hc.1
    let j := k4 n0 - (k + 1); let n_cur := n0 / 16 ^ j
    refine det_param _ (fun c => c.data.regs xP) (fun P_cur c => Nat4Inv w fp hp n0 m0 m_init q0 bs0 (k + 1) c ∧ c.data.regs xP = P_cur) _
      (fun c hc => ⟨hc, rfl⟩) fun P_cur => ?_
    by_cases hex : ∃ bs_cur : List Bool, bs_cur.length = P_cur ∧ bs_cur ++ natBody n_cur = bs0 ++ natBody n0
    swap; · exact det_vac_of fun _ ⟨⟨_, ⟨bs_cur, hA, heq⟩, _⟩, hP⟩ => hex ⟨bs_cur, by rw [← hA.2.2.2.2.2.2.2.1, hP], heq⟩
    obtain ⟨bs_cur, hbs_len, hbs_eq⟩ := hex
    let chunk := List.ofFn (fun t : Fin 8 => (spread4 (n_cur % 16)).testBit t.val)
    have hstep4 : natBody n_cur = chunk ++ natBody (n_cur / 16) := natBody_step4 (div_pow16_ge16 j n0 (by omega))
    have hbs_bound : bs_cur.length + 8 ≤ bs0.length + (BitCodec.encode n0).length := by
      have h1 := congrArg List.length hbs_eq
      rw [hstep4, List.length_append, List.length_append, List.length_ofFn, List.length_append] at h1
      rw [encode_nat_eq_natBody, List.length_append]; omega
    have hS := (nat4Step_det (spec := spec) (M := M) (o + 10) hbody4.left n_cur hw (fits_mono hfn0 (Nat.div_le_self _ _))).mono'
      (Pre' := fun c => Nat4Inv w fp hp n0 m0 m_init q0 bs0 (k + 1) c ∧ c.data.regs xP = P_cur)
      (Q' := fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = spread4 (n_cur % 16) ∧
        c'.data.regs xF = n_cur / 16 ∧ ∀ i : Fin numRegs, i.val < 11 → i ≠ xF → c'.data.regs i = c.data.regs i) ∧
        AppendSt w fp hp m0 q0 bs_cur c ∧ (∀ x, x < hp + 5 → c.data.mem x = m_init x) ∧
        c.data.regs xA = 51 ∧ c.data.regs xS = 85 ∧ c.data.regs xE = 16)
      (fun _ ⟨⟨_, _, hA, hS', _, hF, _⟩, _⟩ => ⟨hA, hS', hF⟩)
      (fun _ _ ⟨⟨_, ⟨bs', hA', heq'⟩, hA, hS', hE, _, hminit⟩, hP⟩ hq =>
        ⟨hq, (prefix_eq_of_append (by rw [hbs_len, ← hA'.2.2.2.2.2.2.2.1, hP]) (heq'.trans hbs_eq.symm)) ▸ hA', hminit, hA, hS', hE⟩) le_rfl
    have hE := emitField_det (spec := spec) (M := M) (o + 10 + 14) 8 (by simpa [nat4BodyCode] using hbody4.right)
      fp hp (spread4 (n_cur % 16)) m0 q0 bs_cur chunk hw (by omega) (by omega)
      (spread4_lt (Nat.mod_lt _ (by omega))) (by simp [chunk]) (fun t ht => by simp only [chunk, List.getElem_ofFn])
      (fits_mono hfP0 hbs_bound)
      (fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show bs_cur.length ≤ bs0.length + (BitCodec.encode n0).length by omega); omega))
    refine ⟨_, (det_seq hS hE fun _ _ _ ⟨⟨hq1, hm1, hu3, _, hk1⟩, hA, _⟩ =>
      ⟨appendSt_of_keep hA hq1 hm1 (rExcl := xF) (by decide) hk1, hu3⟩).mono' (fun _ h => h)
      (fun _ _ _ ⟨⟨⟨_, hm1, _, hF1, hk1⟩, _, hminit, hA, hS', hE'⟩, hA', hm2, hk2⟩ _ => ?_) le_rfl⟩
    have hdn : n0 / 16 ^ (k4 n0 - k) = n_cur / 16 := by rw [show k4 n0 - k = j + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact ⟨by omega, ⟨bs_cur ++ chunk, hA', by rw [hdn, List.append_assoc, ← hstep4, hbs_eq]⟩,
      by rw [hk2 xA (by decide) (by decide), hk1 xA (by decide) (by decide)]; exact hA,
      by rw [hk2 xS (by decide) (by decide), hk1 xS (by decide) (by decide)]; exact hS',
      by rw [hk2 xE (by decide) (by decide), hk1 xE (by decide) (by decide)]; exact hE',
      by rw [hk2 xF (by decide) (by decide), hF1, hdn], fun x hx => by rw [hm2 x hx, hm1, hminit x hx]⟩
  obtain ⟨gL4, hgL4⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.lt xF xE)
    (Nat4Inv w fp hp n0 m0 m_init q0 bs0) (fun _ => 30) hbr4 hj4
    (fun k c pc' ⟨hk, ⟨bs_cur, hA, heq⟩, rest⟩ => ⟨hk, ⟨bs_cur, appendSt_goto pc' hA, heq⟩, rest⟩)
    (fun _ _ ⟨_, _, _, _, hE, hF, _⟩ => by simp only [condHolds, hE, hF, Nat.sub_zero, decide_eq_true_eq]; exact div_pow16_lt16 n0)
    (fun k _ _ ⟨hk, _, _, _, hE, hF, _⟩ => by simp only [condHolds, hE, hF, decide_eq_false_iff_not, not_lt]; exact div_pow16_ge16 (k4 n0 - (k + 1)) n0 (by omega))
    hB4 (k4 n0)
  let m_nat := n0 / 16 ^ (k4 n0); let target := bs0 ++ natBody n0
  have hm_lt16 : m_nat < 16 := div_pow16_lt16 n0
  have hE0 : DetB (spec := spec) w M p (o + 41) 1 (Nat4Inv w fp hp n0 m0 m_init q0 bs0 0) (execs [.const xE 0])
      (fun _ c' => Nat1Inv w fp hp m_nat m0 m_init q0 target (natToBits m_nat).length c') 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const xE 0] (o + 41) hbE0).mono'
      (fun _ _ => ⟨fits_two_pow_le hw (by norm_num), trivial⟩)
      (fun c _ ⟨_, ⟨bs_cur, hA, heq⟩, _, _, _, hF, hminit⟩ _ => by
        simp only [Nat.sub_zero] at heq hF
        exact ⟨le_rfl, ⟨bs_cur, appendSt_noStore hA (by decide) (by decide), by simpa [Nat.sub_self] using heq⟩,
          by gsimp [], by gsimp [hF, m_nat, Nat.sub_self, Nat.pow_zero, Nat.div_one], fun x hx => by gsimp []; exact hminit x hx⟩) le_rfl
  obtain ⟨hbr1, hj1, hbody1⟩ := blockAt_while_parts (by simpa [nat1Loop] using hbL1) (nat1BodyCode_length)
  have hB1 : ∀ k, ∃ gB, DetB (spec := spec) w M p (o + 43) 21
      (Nat1Inv w fp hp m_nat m0 m_init q0 target (k + 1)) gB (fun _ c' => Nat1Inv w fp hp m_nat m0 m_init q0 target k c') 21 := fun k => by
    by_cases hk : k + 1 ≤ (natToBits m_nat).length
    swap; · exact det_vac_of fun _ hc => hk hc.1
    let j := (natToBits m_nat).length - (k + 1); let n_cur := m_nat / 2 ^ j
    refine det_param _ (fun c => c.data.regs xP) (fun P_cur c => Nat1Inv w fp hp m_nat m0 m_init q0 target (k + 1) c ∧ c.data.regs xP = P_cur) _
      (fun c hc => ⟨hc, rfl⟩) fun P_cur => ?_
    by_cases hex : ∃ bs_cur : List Bool, bs_cur.length = P_cur ∧ bs_cur ++ natBody n_cur = target
    swap; · exact det_vac_of fun _ ⟨⟨_, ⟨bs_cur, hA, heq⟩, _⟩, hP⟩ => hex ⟨bs_cur, by rw [← hA.2.2.2.2.2.2.2.1, hP], heq⟩
    obtain ⟨bs_cur, hbs_len, hbs_eq⟩ := hex
    let chunk : List Bool := [true, n_cur.testBit 0]
    have hstep1 : natBody n_cur = chunk ++ natBody (n_cur / 2) := natBody_step1 (div_pow2_pos j m_nat (by omega))
    have hbs_bound : bs_cur.length + 2 ≤ bs0.length + (BitCodec.encode n0).length := by
      have h1 := congrArg List.length hbs_eq
      rw [hstep1, List.length_append, List.length_append] at h1
      simp only [chunk, List.length_cons, List.length_nil, target, List.length_append] at h1
      rw [encode_nat_eq_natBody, List.length_append]; omega
    have hS := (nat1Step_det (spec := spec) (M := M) (o + 43) hbody1.left n_cur hw
      (fits_two_pow_le hw (lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hm_lt16) (by norm_num)))).mono'
      (Pre' := fun c => Nat1Inv w fp hp m_nat m0 m_init q0 target (k + 1) c ∧ c.data.regs xP = P_cur)
      (Q' := fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = (((n_cur &&& 1) <<< 1) ||| 1) ∧ c'.data.regs xF = n_cur / 2 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xF → c'.data.regs i = c.data.regs i) ∧
        AppendSt w fp hp m0 q0 bs_cur c ∧ (∀ x, x < hp + 5 → c.data.mem x = m_init x) ∧ c.data.regs xE = 0)
      (fun _ ⟨⟨_, _, _, hF, _⟩, _⟩ => hF)
      (fun _ _ ⟨⟨_, ⟨bs', hA', heq'⟩, hE, _, hminit⟩, hP⟩ hq =>
        ⟨hq, (prefix_eq_of_append (by rw [hbs_len, ← hA'.2.2.2.2.2.2.2.1, hP]) (heq'.trans hbs_eq.symm)) ▸ hA', hminit, hE⟩) le_rfl
    have hE := emitField_det (spec := spec) (M := M) (o + 43 + 5) 2 (by simpa [nat1BodyCode] using hbody1.right)
      fp hp (((n_cur &&& 1) <<< 1) ||| 1) m0 q0 bs_cur chunk hw (by omega) (by omega)
      (Nat.or_lt_two_pow (by have : n_cur &&& 1 ≤ 1 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; omega) (by norm_num))
      rfl (fun t ht => by
        rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
        · simp [chunk, Nat.testBit_or, Nat.testBit_shiftLeft]
        · rw [Nat.testBit_or, Nat.testBit_shiftLeft, show (1 : Nat).testBit 1 = false by decide,
            Bool.or_false, show 1 - 1 = 0 from rfl, Nat.testBit_and, show (1 : Nat).testBit 0 = true by decide,
            Bool.and_true]; simp [chunk])
      (fits_mono hfP0 hbs_bound)
      (fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show bs_cur.length ≤ bs0.length + (BitCodec.encode n0).length by omega); omega))
    refine ⟨_, (det_seq hS hE fun _ _ _ ⟨⟨hq1, hm1, hu3, _, hk1⟩, hA, _⟩ =>
      ⟨appendSt_of_keep hA hq1 hm1 (rExcl := xF) (by decide) hk1, hu3⟩).mono' (fun _ h => h)
      (fun _ _ _ ⟨⟨⟨_, hm1, _, hF1, hk1⟩, _, hminit, hE'⟩, hA', hm2, hk2⟩ _ => ?_) le_rfl⟩
    have hdn : m_nat / 2 ^ ((natToBits m_nat).length - k) = n_cur / 2 := by
      rw [show (natToBits m_nat).length - k = j + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact ⟨by omega, ⟨bs_cur ++ chunk, hA', by rw [hdn, List.append_assoc, ← hstep1, hbs_eq]⟩,
      by rw [hk2 xE (by decide) (by decide), hk1 xE (by decide) (by decide)]; exact hE',
      by rw [hk2 xF (by decide) (by decide), hF1, hdn], fun x hx => by rw [hm2 x hx, hm1, hminit x hx]⟩
  obtain ⟨gL1, hgL1⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.eq xF xE)
    (Nat1Inv w fp hp m_nat m0 m_init q0 target) (fun _ => 21) hbr1 hj1
    (fun k c pc' ⟨hk, ⟨bs_cur, hA, heq⟩, rest⟩ => ⟨hk, ⟨bs_cur, appendSt_goto pc' hA, heq⟩, rest⟩)
    (fun _ _ ⟨_, _, hE, hF, _⟩ => by simp only [condHolds, hE, hF, Nat.sub_zero, decide_eq_true_eq]; exact div_pow2_zero m_nat)
    (fun k _ _ ⟨hk, _, hE, hF, _⟩ => by
      simp only [condHolds, hE, hF, decide_eq_false_iff_not]
      have := div_pow2_pos ((natToBits m_nat).length - (k + 1)) m_nat (by omega); omega)
    hB1 (natToBits m_nat).length
  have htarget_len : target.length + 2 = bs0.length + (BitCodec.encode n0).length := by
    simp only [target, List.length_append, encode_nat_eq_natBody, List.length_cons, List.length_nil]; omega
  obtain ⟨gZ2, hgZ2⟩ := emitZero2_det (spec := spec) (M := M) (o + 65) hbZ2 fp hp m0 q0 target hw
    (by rw [htarget_len]; exact hfP0)
    (fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show target.length ≤ bs0.length + (BitCodec.encode n0).length by omega); omega))
  have hS1234 := det_seq (det_seq (det_seq hSet hgL4 (fun _ _ _ hq => hq)) hE0 (fun _ _ _ ⟨_, hq⟩ => hq)) hgL1 (fun _ _ _ ⟨_, hq⟩ => hq)
  have hAll := det_seq hS1234 hgZ2 fun _ _ _ ⟨_, _, ⟨bs_cur, hA, heq⟩, _⟩ => by
    simp only [Nat.sub_zero, div_pow2_zero, natBody_zero, List.append_nil] at heq; exact heq ▸ hA
  refine ⟨_, hAll.mono' (fun _ h => h) (fun _ _ _ ⟨⟨_, _, _, _, _, hminit⟩, hAF, hmZ, _⟩ hcm => ?_) ?_⟩
  · rw [show target ++ [false, false] = bs0 ++ BitCodec.encode n0 by simp [target, encode_nat_eq_natBody]] at hAF
    exact ⟨hAF, fun x hx => by rw [hmZ x hx, hminit x hx, hcm]⟩
  · rw [loopTimeVar_const 30, loopTimeVar_const 21]
    have hk4_le : 4 * k4 n0 ≤ bits n0 := le_trans (by unfold k4; omega) (natToBits_length_le n0)
    have hm_le := natToBits_length_lt16 hm_lt16; omega

end Emitters

/-! ## 5. Pure `ghostJoinEval` encoding & budget bounds -/

section JoinPure

theorem encode_publicKey_len (pk : PublicKey) : (BitCodec.encode pk).length = 256 := by
  obtain ⟨⟨l, hl⟩⟩ := pk; change (List.flatMap BitCodec.encode l).length = 256
  rw [List.length_flatMap]
  have hb : ∀ b : BitVec 8, (BitCodec.encode b).length = 8 := encode_bv_length
  simp only [hb, List.map_const', List.sum_replicate, hl, smul_eq_mul]

theorem encode_identityKey_len (ik : IdentityKey) : (BitCodec.encode ik).length = 256 :=
  encode_publicKey_len ik.publicKey

private def encSenderChainVal {ℓ : Nat} {Pt : Type} (sc : (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote) : List Bool :=
  (BitCodec.encode sc.1.1 ++ BitCodec.encode sc.1.2) ++ (BitCodec.encode sc.2.1 ++ BitCodec.encode sc.2.2)

private def encOptSenderChain {ℓ : Nat} {Pt : Type} (sc? : Option (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote) : List Bool :=
  match sc? with | none => [false] | some sc => true :: encSenderChainVal sc

private def encOptChainKey (ck? : Option (BitVec 256 × BitVec 32)) : List Bool :=
  match ck? with | none => [false] | some (ck, idx) => true :: (BitCodec.encode ck ++ BitCodec.encode idx)

private def encMkPair (mk : BitVec 256 × BitVec 32) : List Bool :=
  BitCodec.encode (keyToBytes32 mk.1) ++ BitCodec.encode mk.2

private def encRecvChainVal {ℓ : Nat} {Pt : Type} (rc : (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) : List Bool :=
  BitCodec.encode rc.1 ++ (encOptChainKey rc.2.1 ++ ((rc.2.2.flatMap fun mk => true :: encMkPair mk) ++ [false]))

private theorem encode_ghostJoinEval {ℓ : Nat} {Pt : Type} (parts : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) :
    let (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) := parts
    BitCodec.encode (ghostJoinEval parts) =
      [isB] ++ BitCodec.encode ver ++ BitCodec.encode locId ++ BitCodec.encode remId? ++
      BitCodec.encode rk ++ BitCodec.encode prevCtr ++ encOptSenderChain sc? ++
      (((rcs.take 5).flatMap fun rc => true :: encRecvChainVal rc) ++ [false]) ++
      [pend] ++ BitCodec.encode pqSt ++ BitCodec.encode ep ++
      ((cEps.flatMap fun e => true :: BitCodec.encode e) ++ [false]) := by
  rcases parts with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  have hsc : BitCodec.encode (sc?.map fun ((pub, priv), (ck, idx)) =>
      ({ ratchetKey := { publicKey := pub, privateKey := ⟨keyToBytesVec32 priv⟩ },
         chainKey := { key := ck, index := idx } } : SenderChain)) = encOptSenderChain sc? := by
    cases sc? with
    | none => rfl
    | some sc =>
      rcases sc with ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
      change true :: ((BitCodec.encode pub ++ BitCodec.encode (⟨keyToBytesVec32 priv⟩ : PrivateKey)) ++
        (BitCodec.encode ck ++ BitCodec.encode idx)) = _
      rw [encode_privateKey_keyToBytesVec32]; rfl
  have hrcs : BitCodec.encode ((rcs.take 5).map fun (srk, (ck?, mks)) =>
      ({ senderRatchetKey := srk,
         chainKey := ck?.map fun (ck, idx) => ({ key := ck, index := idx } : ChainKey),
         messageKeys := mks.map fun (sd, ctr) => ({ seed := keyToBytes32 sd, counter := ctr } : MessageKeyGenerator) } : ReceiverChain)) =
      (((rcs.take 5).flatMap fun rc => true :: encRecvChainVal rc) ++ [false]) := by
    rw [encodeList_eq_flatMap, List.flatMap_map]; congr 1
    refine List.flatMap_congr fun ⟨srk, ck?, mks⟩ _ => ?_
    have hck : BitCodec.encode (ck?.map fun (ck, idx) => ({ key := ck, index := idx } : ChainKey)) = encOptChainKey ck? := by
      cases ck? with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
    have hmks : BitCodec.encode (mks.map fun (sd, ctr) => ({ seed := keyToBytes32 sd, counter := ctr } : MessageKeyGenerator)) =
        (mks.flatMap fun mk => true :: encMkPair mk) ++ [false] := by rw [encodeList_eq_flatMap, List.flatMap_map]; rfl
    change true :: (BitCodec.encode srk ++ (BitCodec.encode _ ++ BitCodec.encode _)) = _
    rw [hck, hmks]; rfl
  change BitCodec.encode (boolToParty isB) ++ ((BitCodec.encode ver ++ (BitCodec.encode locId ++
    (BitCodec.encode remId? ++ (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++
      (BitCodec.encode (sc?.map _) ++ (BitCodec.encode ((rcs.take 5).map _) ++ ([pend] ++ BitCodec.encode pqSt)))))))) ++
    (BitCodec.encode ep ++ BitCodec.encode cEps)) = _
  rw [encode_boolToParty, hsc, hrcs, encodeList_eq_flatMap cEps]; simp only [List.append_assoc]

/-- Extra time bound of `ghostStateJoinFin`. -/
@[expose] def ghostJoinExtra {ℓ : Nat} {Pt : Type}
    (parts : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) : Nat :=
  let (_, (_, (_, (_, (_, (_, (_, (ep, (cEps, (_, (rcs, pqSt))))))))))) := parts
  12000 + ((rcs.take 5).map fun x => 3200 + 1700 * x.2.2.length).sum +
    38 * pqSt.length + 8 * bits ep + (cEps.map fun e => 8 * bits e + 170).sum

private theorem encMkPair_length (mk : BitVec 256 × BitVec 32) : (encMkPair mk).length = 321 := by
  unfold encMkPair; rw [List.length_append, encode_eq_fl, List.length_append, fl_length, encode_bv_length,
    show (keyToBytes32 mk.1).length = 32 by unfold keyToBytes32; rw [List.length_ofFn]]; rfl

theorem ghostJoin_len_pos {ℓ : Nat} {Pt : Type} (parts : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) :
    1 ≤ (BitCodec.encode (ghostJoinEval parts)).length := by
  have h := encode_ghostJoinEval parts
  rcases parts with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  simp only at h; rw [h]; simp only [List.length_append, List.length_cons]; omega

theorem ghostJoin_len_le_extra {ℓ : Nat} {Pt : Type} (parts : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) :
    6 + (BitCodec.encode (ghostJoinEval parts)).length ≤ ghostJoinExtra parts := by
  have h := encode_ghostJoinEval parts
  rcases parts with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  simp only at h; rw [h]; unfold ghostJoinExtra
  have hrem : (BitCodec.encode remId?).length ≤ 257 := by
    cases remId? with
    | none => change ([false] : List Bool).length ≤ 257; decide
    | some ik => change (true :: BitCodec.encode ik).length ≤ 257; rw [List.length_cons, encode_identityKey_len]
  have hsc : (encOptSenderChain sc?).length ≤ 801 := by
    cases sc? with
    | none => simp [encOptSenderChain]
    | some sc =>
      rcases sc with ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
      have hp1 : (BitCodec.encode pub).length = 256 := encode_publicKey_len pub
      have hp2 : (BitCodec.encode priv).length = 256 := encode_bv_length priv
      have hp3 : (BitCodec.encode ck).length = 256 := encode_bv_length ck
      have hp4 : (BitCodec.encode idx).length = 32 := encode_bv_length idx
      simp only [encOptSenderChain, encSenderChainVal, List.length_cons, List.length_append, hp1, hp2, hp3, hp4]; omega
  have hrc_aux : ∀ l : List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote,
      (l.flatMap fun rc => true :: encRecvChainVal rc).length ≤ (l.map fun x => 3200 + 1700 * x.2.2.length).sum := by
    intro l; induction l with
    | nil => simp
    | cons rc l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
      have hpk : (BitCodec.encode rc.1).length = 256 := encode_publicKey_len rc.1
      have hck : (encOptChainKey rc.2.1).length ≤ 289 := by
        cases rc.2.1 with
        | none => simp [encOptChainKey]
        | some p => rcases p with ⟨ck, idx⟩; simp only [encOptChainKey, List.length_cons, List.length_append, encode_bv_length]; omega
      have hmks : ∀ m : List (BitVec 256 × BitVec 32), (m.flatMap fun mk => true :: encMkPair mk).length = 322 * m.length := by
        intro m; induction m with | nil => rfl | cons mk mks ihm =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, encMkPair_length, ihm, List.length_cons]; omega
      have hrc1 : (encRecvChainVal rc).length = 256 + (encOptChainKey rc.2.1).length + (322 * rc.2.2.length + 1) := by
        unfold encRecvChainVal; simp only [List.length_append, List.length_cons, List.length_nil, hpk, hmks]; omega
      omega
  have hrc := hrc_aux (rcs.take 5)
  have hce_aux : ∀ l : List Nat, (l.flatMap fun e => true :: BitCodec.encode e).length ≤ (l.map fun e => 8 * bits e + 170).sum := by
    intro l; induction l with | nil => simp | cons e l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
      have := encode_nat_length_le e; omega
  have hce := hce_aux cEps
  have hpq : (BitCodec.encode pqSt).length = 9 * pqSt.length + 1 := by rw [encode_eq_fl, List.length_append, fl_length]; rfl
  have hep := encode_nat_length_le ep
  dsimp only [drRecvChainT, ReductionDsl.PK, ReductionDsl.BV256, ReductionDsl.U32, Ty.denote, AtomicSort.den] at hrc hce ⊢
  simp only [List.length_append, List.length_cons, List.length_nil, encode_bv_length, encode_identityKey_len, hpq]; omega

theorem ghostJoinExtra_le_budget {ℓ : Nat} {Pt : Type} (parts : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) :
    ghostJoinExtra parts ≤
      1377 * (atomicPureOps ℓ Pt).cost .ghostStateJoin +
        1377 * (atomicPureOps ℓ Pt).ioW .ghostStateJoin parts := by
  rcases parts with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  have hioW : (pqSt.length + 31) / 32 + 1 + (bits ep / 256 + 1) + ((cEps : List Nat).map fun e => bits e / 256 + 1).sum +
      ghostStIo (ghostJoinEval (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))) ≤
      (atomicPureOps ℓ Pt).ioW .ghostStateJoin
        (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) := by
    change _ ≤ (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io _ + ghostStIo (ghostJoinEval _)
    simp only [Ty.io, AtomicSort.io]; dsimp only [Ty.denote]; omega
  have hrc_io_aux : ∀ l : List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote,
      (l.map fun x => 3200 + 1700 * x.2.2.length).sum ≤
      1377 * ((l.map fun x =>
        ({ senderRatchetKey := x.1,
           chainKey := (x.2.1.map fun x => ({ key := x.1, index := x.2 } : ChainKey)),
           messageKeys := (x.2.2.map fun x => ({ seed := keyToBytes32 x.1, counter := x.2 } : MessageKeyGenerator)) } : ReceiverChain)).map
        fun rc => 8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum := by
    intro l; induction l with
    | nil => simp
    | cons rc l ih =>
      simp only [List.map_cons, List.sum_cons]
      have hmk : ∀ m : List (BitVec 256 × BitVec 32),
          ((m.map fun x => ({ seed := keyToBytes32 x.1, counter := x.2 } : MessageKeyGenerator)).map
            fun mk : MessageKeyGenerator => (mk.seed.length + 31) / 32 + 2).sum = 3 * m.length := by
        intro m; induction m with | nil => rfl | cons y mks ihm =>
          have hk : (keyToBytes32 y.1).length = 32 := by unfold keyToBytes32; rw [List.length_ofFn]
          simp only [List.map_cons, List.sum_cons, hk, ihm, List.length_cons]; omega
      rw [hmk]; omega
  have hrc_io := hrc_io_aux (rcs.take 5)
  have hce_io_aux : ∀ l : List Nat, (l.map fun e => 8 * bits e + 170).sum ≤
      2754 * (l.map fun e => bits e / 256 + 1).sum := by
    intro l; induction l with | nil => simp | cons e l ih => simp only [List.map_cons, List.sum_cons]; omega
  have hce_io := hce_io_aux cEps
  have hgio : 16 * 1377 + 1377 * ((pqSt.length + 31) / 32 + 1) +
      ((rcs.take 5).map fun x => 3200 + 1700 * x.2.2.length).sum +
      1377 * ((cEps : List Nat).map fun e => bits e / 256 + 1).sum +
      1377 * (bits ep / 256 + 1) ≤
      1377 * ghostStIo (ghostJoinEval (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))) := by
    unfold ghostStIo ghostJoinEval; dsimp only []; simp only [Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl le_rfl) hrc_io) le_rfl) le_rfl
  simp only [ghostJoinExtra]; change _ ≤ 1377 * 16 + _; omega

end JoinPure

/-! ## 6. Spine navigation & `.ghostStateJoin` stages 1–7 -/

section JoinStages1to7

@[expose] def spinePtr (m0 : Nat → Nat) (p0 : Nat) : Nat → Nat
  | 0 => p0
  | k + 1 => m0 (spinePtr m0 p0 k + 1)

@[expose] def navHops : Nat → List (RAMInstr numRegs)
  | 0 => []
  | k + 1 => navHops k ++ [.bin .add u1 u1 u4, .load u1 u1]

@[expose] def navSpineCode (dst k : Nat) : List (RAMInstr numRegs) :=
  [.const u4 1, .const u1 (dst + 1), .bin .add u1 regFp u1, .load u1 u1] ++ navHops k

@[simp] theorem navHops_length : ∀ k, (navHops k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp [navHops, navHops_length k]; omega

@[simp] theorem navSpineCode_length (dst k : Nat) : (navSpineCode dst k).length = 4 + 2 * k := by
  simp [navSpineCode]; omega

private def StreamFits (w hp L : Nat) : Prop := Fits w L ∧ Fits w (hp + 6 + L)
private theorem streamFits_len {w hp L a : Nat} (hSF : StreamFits w hp L) (ha : a ≤ L) : Fits w a := fits_mono hSF.1 ha
private theorem streamFits_addr {w hp L a : Nat} (hSF : StreamFits w hp L) (ha : a ≤ L) :
    Fits w (hp + 5 + a / w + 1) := fits_mono hSF.2 (by have := Nat.div_le_self a w; omega)

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

set_option linter.unusedSimpArgs false in
private theorem navSpine_det (o dst : Nat) : ∀ (k : Nat) (_hb : BlockAt p o (navSpineCode dst k))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool) (_hw : 16 ≤ w)
    (_hslot : fp + (dst + 1) < hp)
    (_hsp_lt : ∀ j < k, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp) (_hfh : Fits w hp),
    DetB (spec := spec) w M p o (4 + 2 * k) (AppendSt w fp hp m0 q0 bs) (execs (navSpineCode dst k))
      (fun _ c' => AppendSt w fp hp m0 q0 bs c' ∧
        c'.data.regs u1 = spinePtr m0 (m0 (fp + (dst + 1))) k ∧ c'.data.regs u4 = 1) (4 + 2 * k) := by
  intro k; induction k with
  | zero =>
    intro hb fp hp m0 q0 bs hw hslot _ hfh
    have hb0 : BlockAt p o [.const u4 1, .const u1 (dst + 1), .bin .add u1 regFp u1, .load u1 u1] := by
      simpa [navSpineCode, navHops] using hb
    exact (det_app_noStore _ 4 hb0 w fp hp m0 q0 bs
      (P := fun _ => True) (Q := fun c' => c'.data.regs u1 = spinePtr m0 (m0 (fp + (dst + 1))) 0 ∧ c'.data.regs u4 = 1)
      (fun c hA _ => by gsafe [hA.fp]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh (by omega), fits_mono hfh (by omega)⟩)
      (fun c hA _ => ⟨by have hm := hA.low _ hslot; gsimp [hA.fp, hm, spinePtr], by gsimp []⟩)).mono'
      (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h) le_rfl
  | succ k ih =>
    intro hb fp hp m0 q0 bs hw hslot hsp_lt hfh
    have heq : navSpineCode dst (k + 1) = navSpineCode dst k ++ [.bin .add u1 u1 u4, .load u1 u1] := by simp [navSpineCode, navHops]
    have hb' : BlockAt p o (navSpineCode dst k ++ [.bin .add u1 u1 u4, .load u1 u1]) := heq ▸ hb
    have hA := ih hb'.left fp hp m0 q0 bs hw hslot (fun j hj => hsp_lt j (by omega)) hfh
    let pk := spinePtr m0 (m0 (fp + (dst + 1))) k
    have hpk_lt : pk + 1 < hp := hsp_lt k (by omega)
    have hB := det_app_noStore (spec := spec) (M := M) [.bin .add u1 u1 u4, .load u1 u1] 2
      (by simpa [navSpineCode_length] using hb'.right) w fp hp m0 q0 bs
      (P := fun c => c.data.regs u1 = pk ∧ c.data.regs u4 = 1)
      (Q := fun c' => c'.data.regs u1 = spinePtr m0 (m0 (fp + (dst + 1))) (k + 1) ∧ c'.data.regs u4 = 1)
      (fun _ _ ⟨hu1, hu4⟩ => by gsafe [hu1, hu4]; exact fits_mono hfh (by omega))
      (fun c hA' ⟨hu1, hu4⟩ => ⟨by have hm := hA'.low _ hpk_lt; gsimp [hu1, hu4, hm, spinePtr]; rfl, by gsimp [hu4]⟩)
    exact (det_chain_le hA hB).congr_g fun c _ _ => by rw [heq, Prims.execs_append]

private theorem navSpine_det_u1 (o dst k : Nat) (hb : BlockAt p o (navSpineCode dst k))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool) (hw : 16 ≤ w)
    (hslot : fp + (dst + 1) < hp) (hsp_lt : ∀ j < k, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hfh : Fits w hp) :
    DetB (spec := spec) w M p o (4 + 2 * k) (AppendSt w fp hp m0 q0 bs) (execs (navSpineCode dst k))
      (fun _ c' => AppendSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = spinePtr m0 (m0 (fp + (dst + 1))) k) (4 + 2 * k) :=
  (navSpine_det o dst k hb fp hp m0 q0 bs hw hslot hsp_lt hfh).mono' (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) le_rfl

@[expose] def emitSpineBoolCode (dst k : Nat) : List (RAMInstr numRegs) :=
  navSpineCode dst k ++ [.load u3 u1] ++ emitFieldCode 1
@[simp] theorem emitSpineBoolCode_length (dst k : Nat) : (emitSpineBoolCode dst k).length = 21 + 2 * k := by
  simp [emitSpineBoolCode]; omega

set_option linter.unusedSimpArgs false in
private theorem emitSpineBool_det (o dst k : Nat) (hb : BlockAt p o (emitSpineBoolCode dst k))
    (fp hp L : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 : List Bool) (b : Bool)
    (hw : 16 ≤ w) (hslot : fp + (dst + 1) < hp)
    (hsp_lt : ∀ j ≤ k, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hval : m0 (spinePtr m0 (m0 (fp + (dst + 1))) k) = if b then 1 else 0)
    (hSF : StreamFits w hp L) (hlen : bs0.length + 1 ≤ L) :
    ∃ g, DetB (spec := spec) w M p o (21 + 2 * k) (AppendSt w fp hp m0 q0 bs0) g
      (fun _ c' => AppendSt w fp hp m0 q0 (bs0 ++ [b]) c') (21 + 2 * k) := by
  let pk := spinePtr m0 (m0 (fp + (dst + 1))) k
  have hpk_lt : pk < hp := by have := hsp_lt k le_rfl; omega
  have hN := navSpine_det_u1 (spec := spec) (M := M) o dst k hb.left.left fp hp m0 q0 bs0 hw hslot
    (fun j hj => hsp_lt j (by omega)) (fits_mono hSF.2 (by omega))
  have hL := det_app_noStore (spec := spec) (M := M) [.load u3 u1] 1 (by simpa [emitSpineBoolCode] using hb.left.right) w fp hp m0 q0 bs0
    (P := fun c => c.data.regs u1 = pk) (Q := fun c' => c'.data.regs u3 = if b then 1 else 0)
    (fun _ _ _ => ⟨trivial, trivial⟩)
    (fun c hA hu1 => by have hm : c.data.mem pk = if b then 1 else 0 := (hA.low pk hpk_lt).trans hval; gsimp [hu1, hm])
  have hE := (emitField_det (spec := spec) (M := M) (o + (4 + 2 * k) + 1) 1
    (by simpa [emitSpineBoolCode, Nat.add_assoc] using hb.right) fp hp (if b then 1 else 0) m0 q0 bs0 [b]
    hw le_rfl (by omega) (by cases b <;> norm_num) rfl
    (fun t ht => by obtain rfl : t = 0 := (by omega); cases b <;> rfl)
    (streamFits_len hSF hlen) (streamFits_addr hSF (by omega))).mono'
    (fun _ h => h) (fun _ _ _ ⟨hA, _, _⟩ => hA) le_rfl
  exact ⟨_, det_chain_le (det_chain hN hL (ltot := 4 + 2 * k + 1)) hE⟩

@[expose] def emitSpineBlobCode (dst k shift o : Nat) : List (RAMInstr numRegs) :=
  navSpineCode dst k ++ [.load u1 u1] ++ emitRawBlobCode shift (o + (5 + 2 * k))
@[simp] theorem emitSpineBlobCode_length (dst k shift o : Nat) : (emitSpineBlobCode dst k shift o).length = 52 + 2 * k := by
  simp [emitSpineBlobCode, emitRawBlobCode_length]; omega

set_option linter.unusedSimpArgs false in
private theorem emitSpineBlob_det (o dst k shift : Nat) (hb : BlockAt p o (emitSpineBlobCode dst k shift o))
    (fp hp hb_base L N ptr : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 blob_bs : List Bool)
    (hw : 16 ≤ w) (hslot : fp + (dst + 1) < hp)
    (hsp_lt : ∀ j ≤ k, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hval : m0 (spinePtr m0 (m0 (fp + (dst + 1))) k) = ptr)
    (hshift : shift ≤ 8) (h8N : 1 <<< shift = 8 * N) (hblob_len : blob_bs.length = 8 * N)
    (hblob : BlobAt w m0 hb_base hp ptr blob_bs) (hSF : StreamFits w hp L) (hlen : bs0.length + 8 * N ≤ L) :
    ∃ g, DetB (spec := spec) w M p o (52 + 2 * k) (AppendSt w fp hp m0 q0 bs0) g
      (fun _ c' => AppendSt w fp hp m0 q0 (bs0 ++ blob_bs) c') (N * 42 + 11 + 2 * k) := by
  let pk := spinePtr m0 (m0 (fp + (dst + 1))) k
  have hpk_lt : pk < hp := by have := hsp_lt k le_rfl; omega
  have hN := navSpine_det_u1 (spec := spec) (M := M) o dst k hb.left.left fp hp m0 q0 bs0 hw hslot
    (fun j hj => hsp_lt j (by omega)) (fits_mono hSF.2 (by omega))
  have hL := det_app_noStore (spec := spec) (M := M) [.load u1 u1] 1 (by simpa [emitSpineBlobCode] using hb.left.right) w fp hp m0 q0 bs0
    (P := fun c => c.data.regs u1 = pk) (Q := fun c' => c'.data.regs u1 = ptr)
    (fun _ _ _ => ⟨trivial, trivial⟩)
    (fun c hA hu1 => by have hm : c.data.mem pk = ptr := (hA.low pk hpk_lt).trans hval; gsimp [hu1, hm])
  have hbE : BlockAt p (o + (5 + 2 * k)) (emitRawBlobCode shift (o + (5 + 2 * k))) := by
    have h0 := hb.right; simp only [List.length_append, navSpineCode_length, List.length_cons, List.length_nil] at h0
    exact (show o + (4 + 2 * k + 1) = o + (5 + 2 * k) by omega) ▸ h0
  obtain ⟨gE, hgE⟩ := emitRawBlob_det (spec := spec) (M := M) shift (o + (5 + 2 * k)) hbE fp hp
    hb_base ptr N m0 q0 bs0 blob_bs hw hshift h8N hblob_len hblob (streamFits_len hSF hlen) (streamFits_addr hSF hlen)
  exact ⟨_, det_chain_le (det_chain hN hL (ltot := 5 + 2 * k)) (hgE.mono' (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)⟩

set_option linter.unusedSimpArgs false in
/-- Shared `navSpine ++ [.load u2 u1, .const u4 0] ++ ite (.eq u2 u4) someCode emitFalseCode` driver. -/
private theorem det_spine_opt_ite {α : Type} {o dst k le tSome tTot fp hp L : Nat}
    {m0 : Nat → Nat} {q0 : Nat} {bs0 : List Bool} {opt : Option α} {encO : Option α → List Bool}
    {someCode : List (RAMInstr numRegs)}
    (hb : BlockAt p o (navSpineCode dst k ++ [.load u2 u1, .const u4 0] ++
      (.branch (.eq u2 u4) (o + (6 + 2 * k) + le + 2) :: someCode ++
        .jump (o + (6 + 2 * k) + (le + 2 + 17)) :: emitFalseCode)))
    (hle : someCode.length = le) (hw : 16 ≤ w) (hslot : fp + (dst + 1) < hp)
    (hsp_lt : ∀ j ≤ k, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hSF : StreamFits w hp L) (hlen : bs0.length + (encO opt).length ≤ L)
    (hNone : opt = none → m0 (spinePtr m0 (m0 (fp + (dst + 1))) k) = 0 ∧ encO none = [false])
    (hSome : ∀ a, opt = some a →
      0 < m0 (spinePtr m0 (m0 (fp + (dst + 1))) k) ∧
      (BlockAt p (o + (6 + 2 * k) + 1) someCode →
        ∃ gS, DetB (spec := spec) w M p (o + (6 + 2 * k) + 1) le
          (fun c => AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u2 = m0 (spinePtr m0 (m0 (fp + (dst + 1))) k)) gS
          (fun _ c' => AppendSt w fp hp m0 q0 (bs0 ++ encO (some a)) c') tSome))
    (ht : (6 + 2 * k) + max 19 (tSome + 2) ≤ tTot) :
    ∃ g, DetB (spec := spec) w M p o ((6 + 2 * k) + (le + 2 + 17))
      (AppendSt w fp hp m0 q0 bs0) g (fun _ c' => AppendSt w fp hp m0 q0 (bs0 ++ encO opt) c') tTot := by
  let pk := spinePtr m0 (m0 (fp + (dst + 1))) k
  have hpk_lt : pk < hp := by have := hsp_lt k le_rfl; omega
  have hbL : BlockAt p (o + (4 + 2 * k)) [.load u2 u1, .const u4 0] := by simpa using hb.left.right
  have hbIte : BlockAt p (o + (6 + 2 * k))
      (.branch (.eq u2 u4) (o + (6 + 2 * k) + le + 2) :: someCode ++
        .jump (o + (6 + 2 * k) + (le + 2 + 17)) :: emitFalseCode) := by
    have h0 := hb.right; simp only [List.length_append, navSpineCode_length, List.length_cons, List.length_nil] at h0
    exact (show o + (4 + 2 * k + 2) = o + (6 + 2 * k) by omega) ▸ h0
  obtain ⟨hbr, hj, hbSome, hbNone⟩ := blockAt_ite_parts hbIte hle
  have hN := navSpine_det_u1 (spec := spec) (M := M) o dst k hb.left.left fp hp m0 q0 bs0 hw hslot
    (fun j hj' => hsp_lt j (by omega)) (fits_mono hSF.2 (by omega))
  have hL := det_app_noStore (spec := spec) (M := M) [.load u2 u1, .const u4 0] 2 hbL w fp hp m0 q0 bs0
    (P := fun c => c.data.regs u1 = pk) (Q := fun c' => c'.data.regs u2 = m0 pk ∧ c'.data.regs u4 = 0)
    (fun _ _ _ => ⟨trivial, fits_two_pow_le hw (by norm_num), trivial⟩)
    (fun c hA hu1 => ⟨by have hm := hA.low pk hpk_lt; gsimp [hu1, hm], by gsimp []⟩)
  have hNL := det_chain hN hL (ltot := 6 + 2 * k)
  cases opt with
  | none =>
    obtain ⟨hm0, henc⟩ := hNone rfl
    rw [henc] at hlen ⊢
    obtain ⟨gF, hgF⟩ := emitFalse_det (spec := spec) (M := M) (o + (6 + 2 * k) + le + 2) hbNone fp hp m0 q0 bs0 hw
      (streamFits_len hSF hlen) (streamFits_addr hSF (by omega))
    have hIte := det_ite_true (spec := spec) (w := w) (M := M) (p := p) (o := o + (6 + 2 * k))
      (le := le) (lt := 17) (tT := 17) (.eq u2 u4)
      (Pre := fun c => AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u2 = m0 pk ∧ c.data.regs u4 = 0)
      hbr hj (hgF.mono' (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)
      (fun _ _ ⟨_, hu2, hu4⟩ => by simp [condHolds, hu2, hu4]; exact hm0) (fun _ _ ⟨hA, _⟩ => appendSt_goto _ hA)
    exact ⟨_, det_chain_le hNL (hIte.mono' (fun _ h => h) (fun _ _ _ h => h) le_rfl) (ht := by omega)⟩
  | some a =>
    obtain ⟨hpos, hS⟩ := hSome a rfl
    obtain ⟨gS, hgS⟩ := hS hbSome
    have hIte := det_ite_false (spec := spec) (w := w) (M := M) (p := p) (o := o + (6 + 2 * k))
      (le := le) (lt := 17) (tE := tSome) (.eq u2 u4)
      (Pre := fun c => AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u2 = m0 pk ∧ c.data.regs u4 = 0)
      hbr hj hgS (fun _ _ ⟨_, hu2, hu4⟩ => by simp [condHolds, hu2, hu4]; change m0 (spinePtr m0 (m0 (fp + (dst + 1))) k) ≠ 0; omega)
      (fun _ _ ⟨hA, hu2, _⟩ => ⟨appendSt_goto _ hA, hu2⟩)
    exact ⟨_, det_chain_le hNL (hIte.mono' (fun _ h => h) (fun _ _ _ h => appendSt_goto _ h) le_rfl) (ht := by omega)⟩

@[expose] def remIdSomeCode (o : Nat) : List (RAMInstr numRegs) :=
  [.load xF u2] ++ emitTrueCode ++ [.copy u1 xF] ++ emitRawBlobCode 8 (o + 19)
@[expose] def emitRemIdCode (dst o : Nat) : List (RAMInstr numRegs) :=
  navSpineCode dst 3 ++ [.load u2 u1, .const u4 0] ++
    (.branch (.eq u2 u4) (o + 80) :: remIdSomeCode (o + 13) ++ .jump (o + 97) :: emitFalseCode)
@[simp] theorem remIdSomeCode_length (o : Nat) : (remIdSomeCode o).length = 66 := by simp [remIdSomeCode, emitRawBlobCode_length]
@[simp] theorem emitRemIdCode_length (dst o : Nat) : (emitRemIdCode dst o).length = 97 := by simp [emitRemIdCode]

set_option linter.unusedSimpArgs false in
private theorem emitRemId_det (o dst : Nat) (hb : BlockAt p o (emitRemIdCode dst o))
    (fp hp hb_base L : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 : List Bool)
    (remId? : Option IdentityKey) (hw : 16 ≤ w) (hslot : fp + (dst + 1) < hp)
    (hsp_lt : ∀ j ≤ 3, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hRepr : Repr w (@sEnc (atomicSig 0 Empty) _) hb_base hp m0 (.opt (.base .idKey)) remId?
      (m0 (spinePtr m0 (m0 (fp + (dst + 1))) 3)))
    (hSF : StreamFits w hp L) (hlen : bs0.length + (BitCodec.encode remId?).length ≤ L) :
    ∃ g, DetB (spec := spec) w M p o 97 (AppendSt w fp hp m0 q0 bs0) g
      (fun _ c' => AppendSt w fp hp m0 q0 (bs0 ++ BitCodec.encode remId?) c') 1385 := by
  refine det_spine_opt_ite (o := o) (dst := dst) (k := 3) (le := 66) (tSome := 1369) (tTot := 1385)
    (encO := BitCodec.encode) (someCode := remIdSomeCode (o + 13))
    (by simpa [emitRemIdCode] using hb) (remIdSomeCode_length _) hw hslot hsp_lt hSF hlen
    (fun h => by subst h; exact ⟨hRepr, rfl⟩) (fun ik h => ?_) (by omega)
  subst h
  set box := m0 (spinePtr m0 (m0 (fp + (dst + 1))) 3)
  obtain ⟨hbox_pos, _, hbox_hp, _, _, hblob_ik⟩ := hRepr
  refine ⟨hbox_pos, fun hbSome => ?_⟩
  set ik_ptr := m0 box
  have hlen_ik : (BitCodec.encode ik).length = 256 := encode_identityKey_len ik
  have hlen_some : bs0.length + 257 ≤ L := by
    change bs0.length + (true :: BitCodec.encode ik).length ≤ L at hlen; rw [List.length_cons, hlen_ik] at hlen; exact hlen
  have hS1 := det_app_noStore (spec := spec) (M := M) [.load xF u2] 1 hbSome.left.left.left w fp hp m0 q0 bs0
    (P := fun c => c.data.regs u2 = box) (Q := fun c' => c'.data.regs xF = ik_ptr)
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun c hA hu2 => by have hm := hA.low box (by omega); gsimp [hu2, hm]; rfl)
  obtain ⟨gT, hgT⟩ := emitTrue_det (spec := spec) (M := M) (o + 14) (by simpa [remIdSomeCode] using hbSome.left.left.right)
    fp hp m0 q0 bs0 hw (streamFits_len hSF (by omega)) (streamFits_addr hSF (by omega))
  have hS2 := hgT.mono' (Pre' := fun c => AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs xF = ik_ptr)
    (Q' := fun _ c' => AppendSt w fp hp m0 q0 (bs0 ++ [true]) c' ∧ c'.data.regs xF = ik_ptr)
    (fun _ h => h.1) (fun _ _ ⟨_, hxF⟩ ⟨hA', _, hk⟩ => ⟨hA', by rw [hk xF (by decide) (by decide), hxF]⟩) le_rfl
  have hS3 := det_app_noStore (spec := spec) (M := M) [.copy u1 xF] 1 (by simpa [remIdSomeCode, Nat.add_assoc] using hbSome.left.right) w fp hp m0 q0 (bs0 ++ [true])
    (P := fun c => c.data.regs xF = ik_ptr) (Q := fun c' => c'.data.regs u1 = ik_ptr)
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ hxF => by gsimp [hxF])
  obtain ⟨gR, hgR⟩ := emitRawBlob_det (spec := spec) (M := M) 8 (o + 32)
    (by simpa [remIdSomeCode, show o + 13 + 19 = o + 32 by omega, Nat.add_assoc] using hbSome.right)
    fp hp hb_base ik_ptr 32 m0 q0 (bs0 ++ [true]) (BitCodec.encode ik) hw le_rfl (by decide) hlen_ik hblob_ik
    (streamFits_len hSF (by simp; omega)) (streamFits_addr hSF (by simp; omega))
  refine ⟨_, (det_chain_le (det_chain (det_chain hS1 hS2 (ltot := 18)) hS3 (ltot := 19))
    (hgR.mono' (fun _ h => h) (fun _ _ _ h => h.1) le_rfl) (ltot := 66) (ttot := 1369)).mono'
    (fun _ h => h) (fun _ _ _ hA' => by
      change AppendSt w fp hp m0 q0 (bs0 ++ (true :: BitCodec.encode ik)) _
      simpa [List.append_assoc] using hA') le_rfl⟩

@[expose] def scPubNav  : List (RAMInstr numRegs) := [.load u1 regHp, .load u1 u1, .load u1 u1]
@[expose] def scPrivNav : List (RAMInstr numRegs) := [.load u1 regHp, .load u1 u1, .const u4 1, .bin .add u1 u1 u4, .load u1 u1]
@[expose] def scCkNav   : List (RAMInstr numRegs) := [.load u1 regHp, .const u4 1, .bin .add u1 u1 u4, .load u1 u1, .load u1 u1]
@[expose] def scIdxNav  : List (RAMInstr numRegs) := [.load u1 regHp, .const u4 1, .bin .add u1 u1 u4, .load u1 u1, .bin .add u1 u1 u4, .load u1 u1]

@[expose] def scSomeCode (o : Nat) : List (RAMInstr numRegs) :=
  [.load u1 u2, .store regHp u1] ++ emitTrueCode ++
    (scPubNav ++ emitRawBlobCode 8 (o + 22)) ++ (scPrivNav ++ emitRawBlobCode 8 (o + 74)) ++
    (scCkNav ++ emitRawBlobCode 8 (o + 126)) ++ (scIdxNav ++ emitRawBlobCode 5 (o + 179))

@[expose] def emitScCode (dst o : Nat) : List (RAMInstr numRegs) :=
  navSpineCode dst 9 ++ [.load u2 u1, .const u4 0] ++
    (.branch (.eq u2 u4) (o + 252) :: scSomeCode (o + 25) ++ .jump (o + 269) :: emitFalseCode)

@[simp] theorem scSomeCode_length (o : Nat) : (scSomeCode o).length = 226 := by
  simp [scSomeCode, scPubNav, scPrivNav, scCkNav, scIdxNav, emitRawBlobCode_length]
@[simp] theorem emitScCode_length (dst o : Nat) : (emitScCode dst o).length = 269 := by simp [emitScCode]

set_option linter.unusedSimpArgs false in
private theorem scNavEmit_det (o shift N nlen : Nat) (nav : List (RAMInstr numRegs))
    (hb : BlockAt p o (nav ++ emitRawBlobCode shift (o + nlen)))
    (fp hp hb_base L sc_ptr target : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs blob : List Bool)
    (hw : 16 ≤ w) (hshift : shift ≤ 8) (h8N : 1 <<< shift = 8 * N) (hlenB : blob.length = 8 * N)
    (hblob : BlobAt w m0 hb_base hp target blob) (hSF : StreamFits w hp L) (hlen : bs.length + 8 * N ≤ L)
    (hNav : BlockAt p o nav → DetB (spec := spec) w M p o nlen
      (fun c => AppendSt w fp hp m0 q0 bs c ∧ c.data.mem hp = sc_ptr) (execs nav)
      (fun _ c' => (AppendSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = target) ∧ c'.data.mem hp = sc_ptr) 6)
    (hnlen : nav.length = nlen := by rfl) :
    ∃ g, DetB (spec := spec) w M p o (nlen + 47)
      (fun c => AppendSt w fp hp m0 q0 bs c ∧ c.data.mem hp = sc_ptr) g
      (fun _ c' => AppendSt w fp hp m0 q0 (bs ++ blob) c' ∧ c'.data.mem hp = sc_ptr) (N * 42 + 12) := by
  obtain ⟨gR, hgR⟩ := emitRawBlob_det (spec := spec) (M := M) shift (o + nlen) (hnlen ▸ hb.right)
    fp hp hb_base target N m0 q0 bs blob hw hshift h8N hlenB hblob (streamFits_len hSF hlen) (streamFits_addr hSF hlen)
  have hF := det_frame_hp (F := fun m => m hp = sc_ptr) (fun _ _ hm hs => (hm hp (by omega)).trans hs) hgR
  exact ⟨_, det_chain_le (hNav hb.left) hF (ltot := nlen + 47) (ttot := N * 42 + 12)⟩

set_option linter.unusedSimpArgs false in
private theorem emitSc_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o dst : Nat) (hb : BlockAt p o (emitScCode dst o))
    (fp hp hb_base L : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 : List Bool)
    (sc? : Option (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (hw : 16 ≤ w) (hslot : fp + (dst + 1) < hp)
    (hsp_lt : ∀ j ≤ 9, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hRepr : Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base hp m0
      (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) sc? (m0 (spinePtr m0 (m0 (fp + (dst + 1))) 9)))
    (hSF : StreamFits w hp L) (hlen : bs0.length + (encOptSenderChain sc?).length ≤ L) :
    ∃ g, DetB (spec := spec) w M p o 269 (AppendSt w fp hp m0 q0 bs0) g
      (fun _ c' => AppendSt w fp hp m0 q0 (bs0 ++ encOptSenderChain sc?) c') 4300 := by
  refine det_spine_opt_ite (o := o) (dst := dst) (k := 9) (le := 226) (tSome := 4273) (tTot := 4300)
    (encO := encOptSenderChain) (someCode := scSomeCode (o + 25))
    (by simpa [emitScCode] using hb) (scSomeCode_length _) hw hslot hsp_lt hSF hlen
    (fun h => by subst h; exact ⟨hRepr, rfl⟩) (fun sc h => ?_) (by omega)
  subst h; rcases sc with ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
  set box := m0 (spinePtr m0 (m0 (fp + (dst + 1))) 9)
  obtain ⟨hbox_pos, _, hbox_hp, _, _, hsc_hp, ⟨_, _, hp1_hp, ⟨_, _, hbPub⟩, ⟨_, _, hbPriv⟩⟩,
    ⟨_, _, hp2_hp, ⟨_, _, hbCk⟩, ⟨_, _, hbIdx⟩⟩⟩ := hRepr
  refine ⟨hbox_pos, fun hbSome => ?_⟩
  set sc_ptr := m0 box
  set p1 := m0 sc_ptr; set p2 := m0 (sc_ptr + 1)
  have hfh : Fits w hp := fits_mono hSF.2 (by omega)
  have hl1 := encode_publicKey_len pub; have hl2 := encode_bv_length priv
  have hl3 := encode_bv_length ck; have hl4 := encode_bv_length idx
  have hlen_sc : bs0.length + 801 ≤ L := by
    simp only [encOptSenderChain, encSenderChainVal, List.length_cons, List.length_append, hl1, hl2, hl3, hl4] at hlen; omega
  have hInit := det_app_scr (spec := spec) (M := M) [.load u1 u2, .store regHp u1] 2 hbSome.left.left.left.left.left w fp hp m0 q0 bs0
    (P := fun c => c.data.regs u2 = box) (Q := fun c' => c'.data.mem hp = sc_ptr)
    (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
    (fun c hA _ a ha => by gsimp [hA.hp]; exact ite_eq_right (by omega))
    (fun c hA hu2 => by have hm := hA.low box (by omega); gsimp [hA.hp, hu2, hm]; rfl)
  obtain ⟨gT, hgT⟩ := emitTrue_det (spec := spec) (M := M) (o + 27) (by simpa [scSomeCode] using hbSome.left.left.left.left.right)
    fp hp m0 q0 bs0 hw (streamFits_len hSF (by omega)) (streamFits_addr hSF (by omega))
  have hT1 := det_frame_hp (F := fun m => m hp = sc_ptr)
    (fun _ _ hm hs => (hm hp (by omega)).trans hs) (hgT.mono' (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) le_rfl)
  have hIT := det_chain hInit hT1 (ltot := 19)
  let bs1 := bs0 ++ [true]; let bs2 := bs1 ++ BitCodec.encode pub
  let bs3 := bs2 ++ BitCodec.encode priv; let bs4 := bs3 ++ BitCodec.encode ck
  have mkNav : ∀ (nav : List (RAMInstr numRegs)) (nlen oN target : Nat) (bs : List Bool),
      (∀ c, AppendSt w fp hp m0 q0 bs c → c.data.mem hp = sc_ptr → SafeAll w nav c) →
      (∀ c, AppendSt w fp hp m0 q0 bs c → c.data.mem hp = sc_ptr → (execs nav c).data.regs u1 = target) →
      nav.length = nlen → progPreserves isAppReg nav = true → progNoStore nav = true → nlen ≤ 6 →
      BlockAt p oN nav →
      DetB (spec := spec) w M p oN nlen (fun c => AppendSt w fp hp m0 q0 bs c ∧ c.data.mem hp = sc_ptr)
        (execs nav) (fun _ c' => (AppendSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = target) ∧ c'.data.mem hp = sc_ptr) 6 :=
    fun nav nlen oN target bs hs hp' hlen hpr hns hle hbN =>
      (det_app_noStore (spec := spec) (M := M) (P := fun c => c.data.mem hp = sc_ptr)
        (Q := fun c' => c'.data.regs u1 = target ∧ c'.data.mem hp = sc_ptr)
        nav nlen hbN w fp hp m0 q0 bs hs
        (fun c hA hm => ⟨hp' c hA hm, by rw [(execs_noStore nav c hns).2]; exact hm⟩) hlen hpr hns).mono'
        (fun _ h => h) (fun _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) hle
  obtain ⟨_, hPub⟩ := scNavEmit_det (o + 44) 8 32 3 scPubNav (by simpa [scSomeCode, show o + 25 + 22 = o + 47 by omega, Nat.add_assoc] using hbSome.left.left.left.right)
    fp hp hb_base L sc_ptr (m0 p1) m0 q0 bs1 (BitCodec.encode pub) hw le_rfl (by decide) hl1 hbPub hSF (by simp [bs1]; omega)
    (mkNav scPubNav 3 _ _ _ (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩) (fun c hA hm => by
      have e1 : c.data.mem sc_ptr = p1 := hA.low sc_ptr (by omega)
      have e2 := hA.low p1 (by omega)
      gsimp [scPubNav, hA.hp, hm, e1, e2]) rfl rfl rfl (by decide))
  obtain ⟨_, hPriv⟩ := scNavEmit_det (o + 94) 8 32 5 scPrivNav (by simpa [scSomeCode, scPubNav, emitRawBlobCode_length, show o + 25 + 74 = o + 99 by omega, Nat.add_assoc] using hbSome.left.left.right)
    fp hp hb_base L sc_ptr (m0 (p1 + 1)) m0 q0 bs2 (BitCodec.encode priv) hw le_rfl (by decide) hl2 hbPriv hSF (by simp [bs2, bs1, hl1]; omega)
    (mkNav scPrivNav 5 _ _ _ (fun c hA hm => by
      have e1 : c.data.mem sc_ptr = p1 := hA.low sc_ptr (by omega); gsafe [scPrivNav, hA.hp, hm, e1]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh (by omega)⟩) (fun c hA hm => by
      have e1 : c.data.mem sc_ptr = p1 := hA.low sc_ptr (by omega); have e2 := hA.low (p1 + 1) (by omega)
      gsimp [scPrivNav, hA.hp, hm, e1, e2]) rfl rfl rfl (by decide))
  obtain ⟨_, hCk⟩ := scNavEmit_det (o + 146) 8 32 5 scCkNav (by simpa [scSomeCode, scPubNav, scPrivNav, emitRawBlobCode_length, show o + 25 + 126 = o + 151 by omega, Nat.add_assoc] using hbSome.left.right)
    fp hp hb_base L sc_ptr (m0 p2) m0 q0 bs3 (BitCodec.encode ck) hw le_rfl (by decide) hl3 hbCk hSF (by simp [bs3, bs2, bs1, hl1, hl2]; omega)
    (mkNav scCkNav 5 _ _ _ (fun c hA hm => by
      gsafe [scCkNav, hA.hp, hm]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh (by omega)⟩) (fun c hA hm => by
      have e1 : c.data.mem (sc_ptr + 1) = p2 := hA.low (sc_ptr + 1) (by omega); have e2 := hA.low p2 (by omega)
      gsimp [scCkNav, hA.hp, hm, e1, e2]) rfl rfl rfl (by decide))
  obtain ⟨_, hIdx⟩ := scNavEmit_det (o + 198) 5 4 6 scIdxNav (by simpa [scSomeCode, scPubNav, scPrivNav, scCkNav, emitRawBlobCode_length, show o + 25 + 179 = o + 204 by omega, Nat.add_assoc] using hbSome.right)
    fp hp hb_base L sc_ptr (m0 (p2 + 1)) m0 q0 bs4 (BitCodec.encode idx) hw (by omega) (by decide) hl4 hbIdx hSF (by simp [bs4, bs3, bs2, bs1, hl1, hl2, hl3]; omega)
    (mkNav scIdxNav 6 _ _ _ (fun c hA hm => by
      have e1 : c.data.mem (sc_ptr + 1) = p2 := hA.low (sc_ptr + 1) (by omega); gsafe [scIdxNav, hA.hp, hm, e1]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh (by omega), fits_mono hfh (by omega)⟩) (fun c hA hm => by
      have e1 : c.data.mem (sc_ptr + 1) = p2 := hA.low (sc_ptr + 1) (by omega); have e2 := hA.low (p2 + 1) (by omega)
      gsimp [scIdxNav, hA.hp, hm, e1, e2]) rfl rfl rfl (by decide))
  have hAll := det_chain_le (det_chain (det_chain (det_chain hIT hPub (ltot := 69)) hPriv (ltot := 121)) hCk (ltot := 173)) hIdx (ltot := 226) (ttot := 4273)
  refine ⟨_, hAll.mono' (fun _ h => h) (fun _ _ _ h => ?_) le_rfl⟩
  have heq : bs4 ++ BitCodec.encode idx = bs0 ++ encOptSenderChain (some ((pub, priv), (ck, idx))) := by
    simp [bs4, bs3, bs2, bs1, encOptSenderChain, encSenderChainVal, List.append_assoc]
  exact heq ▸ h.1

end JoinStages1to7

/-! ## 7. `.ghostStateJoin` stages 8–12 (`rcs.take 5`, `pend`, `pqSt`, `ep`, `cEps`) -/

section JoinStages8to12

theorem cellPtr_succ_right (mem : Nat → Nat) :
    ∀ (k p : Nat), cellPtr mem p (k + 1) = mem (cellPtr mem p k + 1)
  | 0, _ => rfl
  | k + 1, p => cellPtr_succ_right mem k (mem (p + 1))

private theorem map_const_sum {α : Type} (c : Nat) : ∀ (l : List α), (l.map fun _ => c).sum = c * l.length
  | [] => by simp
  | _ :: xs => by simp only [List.map_cons, List.sum_cons, List.length_cons, map_const_sum c xs, Nat.mul_add, Nat.mul_one]; omega

@[expose] def emitPqStCode (dst o : Nat) : List (RAMInstr numRegs) := navSpineCode dst 11 ++ emitBytesCode (o + 26)
@[simp] theorem emitPqStCode_length (dst o : Nat) : (emitPqStCode dst o).length = 86 := by simp [emitPqStCode, emitBytesCode_length]

@[expose] def emitEpCode (dst o : Nat) : List (RAMInstr numRegs) := navSpineCode dst 7 ++ [.load xF u1] ++ emitNatCode (o + 19)
@[simp] theorem emitEpCode_length (dst o : Nat) : (emitEpCode dst o).length = 101 := by simp [emitEpCode]

@[expose] def cEpsInitCode : List (RAMInstr numRegs) :=
  [.load u1 u1, .load u2 u1, .store regHp u2,
   .bin .add u1 u1 u4, .load u5 u1, .bin .add u3 regHp u4, .store u3 u5, .const u4 0]
@[expose] def cEpsSetup (dst : Nat) : List (RAMInstr numRegs) := navSpineCode dst 8 ++ cEpsInitCode
@[expose] def cEpsLoadCell : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .add u3 regHp u4, .load u1 u3, .load xF u1, .bin .add u1 u1 u4, .load u5 u1, .store u3 u5]
@[expose] def cEpsDec : List (RAMInstr numRegs) :=
  [.const u4 1, .load u2 regHp, .bin .sub u2 u2 u4, .store regHp u2, .const u4 0]
@[expose] def cEpsBody (oB : Nat) : List (RAMInstr numRegs) :=
  emitTrueCode ++ cEpsLoadCell ++ emitNatCode (oB + 24) ++ cEpsDec
@[expose] def cEpsLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 113) :: cEpsBody (oL + 1) ++ [.jump oL]
@[expose] def emitCEpsCode (dst o : Nat) : List (RAMInstr numRegs) :=
  cEpsSetup dst ++ cEpsLoop (o + 28) ++ emitFalseCode

@[simp] theorem cEpsSetup_length (dst : Nat) : (cEpsSetup dst).length = 28 := by simp [cEpsSetup, cEpsInitCode]
@[simp] theorem cEpsBody_length (oB : Nat) : (cEpsBody oB).length = 111 := by simp [cEpsBody, cEpsLoadCell, cEpsDec]
@[simp] theorem cEpsLoop_length (oL : Nat) : (cEpsLoop oL).length = 113 := by simp [cEpsLoop]
@[simp] theorem emitCEpsCode_length (dst o : Nat) : (emitCEpsCode dst o).length = 158 := by simp [emitCEpsCode]

@[expose] def ckSavePair : List (RAMInstr numRegs) := [.load u5 u2, .const u4 3, .bin .add u3 regHp u4, .store u3 u5]
@[expose] def ckKeyNav : List (RAMInstr numRegs) := [.const u4 3, .bin .add u3 regHp u4, .load u5 u3, .load u1 u5]
@[expose] def ckIdxNav : List (RAMInstr numRegs) := [.const u4 3, .bin .add u3 regHp u4, .load u5 u3, .const u4 1, .bin .add u5 u5 u4, .load u1 u5]
@[expose] def ckSomeCode (oCK : Nat) : List (RAMInstr numRegs) :=
  ckSavePair ++ emitTrueCode ++ (ckKeyNav ++ emitRawBlobCode 8 (oCK + 25)) ++ (ckIdxNav ++ emitRawBlobCode 5 (oCK + 78))
@[expose] def ckIteCode (oCKI : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oCKI + 127) :: ckSomeCode (oCKI + 1) ++ .jump (oCKI + 144) :: emitFalseCode

@[expose] def mkSetup : List (RAMInstr numRegs) :=
  [.const u4 2, .bin .add u3 regHp u4, .load u1 u3, .const u4 1, .bin .add u1 u1 u4,
   .load u1 u1, .load u2 u1, .store u3 u2, .bin .add u1 u1 u4, .load u5 u1,
   .bin .add u3 u3 u4, .store u3 u5, .const u4 0]
@[expose] def mkSeedNav : List (RAMInstr numRegs) :=
  [.const u4 3, .bin .add u3 regHp u4, .load u5 u3, .load u5 u5, .load u1 u5]
@[expose] def mkCtrNav : List (RAMInstr numRegs) :=
  [.const u4 3, .bin .add u3 regHp u4, .load u2 u3, .load u5 u2, .const u4 1,
   .bin .add u2 u2 u4, .load u2 u2, .store u3 u2, .bin .add u5 u5 u4, .load u1 u5]
@[expose] def mkDec : List (RAMInstr numRegs) :=
  [.const u4 2, .bin .add u3 regHp u4, .load u2 u3, .const u4 1, .bin .sub u2 u2 u4, .store u3 u2, .const u4 0]
@[expose] def mkBody (oMB : Nat) : List (RAMInstr numRegs) :=
  emitTrueCode ++ mkSeedNav ++ emitFramedBv256Code (oMB + 22) ++ mkCtrNav ++ emitRawBlobCode 5 (oMB + 98) ++ mkDec
@[expose] def mkLoop (oML : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oML + 154) :: mkBody (oML + 1) ++ [.jump oML]
@[expose] def mkSectionCode (oMS : Nat) : List (RAMInstr numRegs) :=
  mkSetup ++ mkLoop (oMS + 13) ++ emitFalseCode

@[expose] def rcInitCode : List (RAMInstr numRegs) :=
  [.load u1 u1, .load u2 u1, .const u5 5, .bin .sub u5 u2 u5, .bin .sub u2 u2 u5,
   .store regHp u2, .bin .add u1 u1 u4, .load u5 u1, .bin .add u3 regHp u4, .store u3 u5, .const u4 0]
@[expose] def rcSetup (dst : Nat) : List (RAMInstr numRegs) := navSpineCode dst 10 ++ rcInitCode
@[expose] def rcHeadNav : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .add u3 regHp u4, .load u2 u3, .load u5 u2,
   .bin .add u2 u2 u4, .load u2 u2, .store u3 u2, .load u1 u5,
   .bin .add u5 u5 u4, .load u5 u5, .bin .add u3 u3 u4, .store u3 u5]
@[expose] def ckLoadCode : List (RAMInstr numRegs) :=
  [.const u4 2, .bin .add u3 regHp u4, .load u1 u3, .load u2 u1, .const u4 0]
@[expose] def rcBody (oRB : Nat) : List (RAMInstr numRegs) :=
  emitTrueCode ++ rcHeadNav ++ emitRawBlobCode 8 (oRB + 29) ++
    ckLoadCode ++ ckIteCode (oRB + 81) ++ mkSectionCode (oRB + 225) ++ cEpsDec
@[expose] def rcLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 416) :: rcBody (oL + 1) ++ [.jump oL]
@[expose] def emitRecvChainsCode (dst o : Nat) : List (RAMInstr numRegs) :=
  rcSetup dst ++ rcLoop (o + 35) ++ emitFalseCode

@[simp] theorem ckSomeCode_length (oCK : Nat) : (ckSomeCode oCK).length = 125 := by
  simp [ckSomeCode, ckSavePair, ckKeyNav, ckIdxNav, emitRawBlobCode_length]
@[simp] theorem ckIteCode_length (oCKI : Nat) : (ckIteCode oCKI).length = 144 := by simp [ckIteCode]
@[simp] theorem mkBody_length (oMB : Nat) : (mkBody oMB).length = 152 := by
  simp [mkBody, mkSeedNav, mkCtrNav, mkDec, emitFramedBv256Code_length, emitRawBlobCode_length]
@[simp] theorem mkLoop_length (oML : Nat) : (mkLoop oML).length = 154 := by simp [mkLoop]
@[simp] theorem mkSectionCode_length (oMS : Nat) : (mkSectionCode oMS).length = 184 := by simp [mkSectionCode, mkSetup]
@[simp] theorem rcSetup_length (dst : Nat) : (rcSetup dst).length = 35 := by simp [rcSetup, rcInitCode]
@[simp] theorem rcBody_length (oRB : Nat) : (rcBody oRB).length = 414 := by
  simp [rcBody, rcHeadNav, ckLoadCode, cEpsDec, emitRawBlobCode_length]
@[simp] theorem rcLoop_length (oL : Nat) : (rcLoop oL).length = 416 := by simp [rcLoop]
@[simp] theorem emitRecvChainsCode_length (dst o : Nat) : (emitRecvChainsCode dst o).length = 468 := by
  simp [emitRecvChainsCode]

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private abbrev Scr2 (hp s0 s1 : Nat) (m : Nat → Nat) : Prop := m hp = s0 ∧ m (hp + 1) = s1
private abbrev Scr3 (hp s0 s1 s2 : Nat) (m : Nat → Nat) : Prop := m hp = s0 ∧ m (hp + 1) = s1 ∧ m (hp + 2) = s2
private abbrev Scr4 (hp s0 s1 s2 s3 : Nat) (m : Nat → Nat) : Prop :=
  m hp = s0 ∧ m (hp + 1) = s1 ∧ m (hp + 2) = s2 ∧ m (hp + 3) = s3

private theorem scr2_frame {hp s0 s1 : Nat} (m m' : Nat → Nat) (hm : ∀ x, x < hp + 5 → m' x = m x)
    (h : Scr2 hp s0 s1 m) : Scr2 hp s0 s1 m' := ⟨(hm _ (by omega)).trans h.1, (hm _ (by omega)).trans h.2⟩
private theorem scr3_frame {hp s0 s1 s2 : Nat} (m m' : Nat → Nat) (hm : ∀ x, x < hp + 5 → m' x = m x)
    (h : Scr3 hp s0 s1 s2 m) : Scr3 hp s0 s1 s2 m' :=
  ⟨(hm _ (by omega)).trans h.1, (hm _ (by omega)).trans h.2.1, (hm _ (by omega)).trans h.2.2⟩
private theorem scr4_frame {hp s0 s1 s2 s3 : Nat} (m m' : Nat → Nat) (hm : ∀ x, x < hp + 5 → m' x = m x)
    (h : Scr4 hp s0 s1 s2 s3 m) : Scr4 hp s0 s1 s2 s3 m' :=
  ⟨(hm _ (by omega)).trans h.1, (hm _ (by omega)).trans h.2.1, (hm _ (by omega)).trans h.2.2.1, (hm _ (by omega)).trans h.2.2.2⟩

private theorem emitPqSt_det (o dst : Nat) (hb : BlockAt p o (emitPqStCode dst o))
    (fp hp hb_base L : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 : List Bool)
    (pqSt : List (BitVec 8)) (hw : 16 ≤ w) (hslot : fp + (dst + 1) < hp)
    (hsp_lt : ∀ j ≤ 10, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hblob : BlobAt w m0 hb_base hp (spinePtr m0 (m0 (fp + (dst + 1))) 11) (BitCodec.encode pqSt))
    (hSF : StreamFits w hp L) (hlen : bs0.length + (BitCodec.encode pqSt).length ≤ L) :
    ∃ g, DetB (spec := spec) w M p o 86 (AppendSt w fp hp m0 q0 bs0) g
      (fun _ c' => AppendSt w fp hp m0 q0 (bs0 ++ BitCodec.encode pqSt) c') (pqSt.length * 38 + 49) := by
  have hpq_len : (BitCodec.encode pqSt).length = 9 * pqSt.length + 1 := by rw [encode_eq_fl, List.length_append, fl_length]; rfl
  have hN := navSpine_det_u1 (spec := spec) (M := M) o dst 11 hb.left fp hp m0 q0 bs0 hw hslot
    (fun j hj => hsp_lt j (by omega)) (fits_mono hSF.2 (by omega))
  obtain ⟨gB, hgB⟩ := emitBytes_det (spec := spec) (M := M) (o + 26) (by simpa [emitPqStCode] using hb.right)
    fp hp hb_base (spinePtr m0 (m0 (fp + (dst + 1))) 11) m0 q0 bs0 pqSt hw hblob
    (streamFits_len hSF (hpq_len ▸ hlen)) (streamFits_addr hSF (hpq_len ▸ hlen))
  exact ⟨_, det_chain_le hN (hgB.mono' (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)⟩

set_option linter.unusedSimpArgs false in
private theorem emitEp_det (o dst : Nat) (hb : BlockAt p o (emitEpCode dst o))
    (fp hp L ep : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 : List Bool)
    (hw : 16 ≤ w) (hslot : fp + (dst + 1) < hp)
    (hsp_lt : ∀ j ≤ 7, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hval : m0 (spinePtr m0 (m0 (fp + (dst + 1))) 7) = ep) (hfep : Fits w ep)
    (hSF : StreamFits w hp L) (hlen : bs0.length + (BitCodec.encode ep).length ≤ L) :
    ∃ g, DetB (spec := spec) w M p o 101 (AppendSt w fp hp m0 q0 bs0) g
      (fun _ c' => AppendSt w fp hp m0 q0 (bs0 ++ BitCodec.encode ep) c') (8 * bits ep + 144) := by
  set p7 := spinePtr m0 (m0 (fp + (dst + 1))) 7
  have hp7_lt : p7 < hp := by have := hsp_lt 7 le_rfl; omega
  have hN := navSpine_det_u1 (spec := spec) (M := M) o dst 7 hb.left.left fp hp m0 q0 bs0 hw hslot
    (fun j hj => hsp_lt j (by omega)) (fits_mono hSF.2 (by omega))
  have hL := det_app_noStore (spec := spec) (M := M) [.load xF u1] 1 (by simpa [emitEpCode] using hb.left.right) w fp hp m0 q0 bs0
    (P := fun c => c.data.regs u1 = p7) (Q := fun c' => c'.data.regs xF = ep)
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun c hA hu1 => by have hm := (hA.low p7 hp7_lt).trans hval; gsimp [hu1, hm])
  obtain ⟨gE, hgE⟩ := emitNat_det (spec := spec) (M := M) (o + 19) (by simpa [emitEpCode, Nat.add_assoc] using hb.right)
    fp hp ep m0 q0 bs0 hw hfep (streamFits_len hSF hlen) (streamFits_addr hSF hlen)
  exact ⟨_, det_chain_le (det_chain hN hL (ltot := 19)) (hgE.mono' (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)⟩

set_option linter.unusedSimpArgs false in
private theorem emitCEps_det (o dst : Nat) (hb : BlockAt p o (emitCEpsCode dst o))
    (fp hp hb_base L : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 : List Bool)
    (cEps : List Nat) (hw : 16 ≤ w) (hslot : fp + (dst + 1) < hp)
    (hsp_lt : ∀ j ≤ 8, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hRepr : Repr w (@sEnc (atomicSig 0 Empty) _) hb_base hp m0 (.list .nat) cEps
      (m0 (spinePtr m0 (m0 (fp + (dst + 1))) 8)))
    (hSF : StreamFits w hp L) (hlen : bs0.length + ((cEps.flatMap fun e => true :: BitCodec.encode e).length + 1) ≤ L) :
    ∃ g, DetB (spec := spec) w M p o 158 (AppendSt w fp hp m0 q0 bs0) g
      (fun _ c' => AppendSt w fp hp m0 q0 (bs0 ++ ((cEps.flatMap fun e => true :: BitCodec.encode e) ++ [false])) c')
      (50 + (cEps.map fun e => 8 * bits e + 170).sum) := by
  set p8 := spinePtr m0 (m0 (fp + (dst + 1))) 8; set lp := m0 p8
  obtain ⟨_, _, hlp_hp, hm_lp, hfcEps_len, hcells⟩ := hRepr
  have hp8_lt : p8 < hp := by have := hsp_lt 8 le_rfl; omega
  have hfh4 : Fits w (hp + 4) := fits_mono hSF.2 (by omega)
  let Inv (rem : Nat) (c : RAMCfg numRegs) : Prop :=
    rem ≤ cEps.length ∧ AppendSt w fp hp m0 q0 (bs0 ++ (cEps.take (cEps.length - rem)).flatMap fun e => true :: BitCodec.encode e) c ∧
    Scr2 hp rem (cellPtr m0 (m0 (lp + 1)) (cEps.length - rem)) c.data.mem ∧ c.data.regs u2 = rem ∧ c.data.regs u4 = 0
  have hSN := navSpine_det (spec := spec) (M := M) o dst 8 hb.left.left.left fp hp m0 q0 bs0 hw hslot
    (fun j hj => hsp_lt j (by omega)) (fits_mono hfh4 (by omega))
  have hSI := (det_app_scr (spec := spec) (M := M) cEpsInitCode 8 (by simpa [cEpsSetup] using hb.left.left.right) w fp hp m0 q0 bs0
    (P := fun c => c.data.regs u1 = p8 ∧ c.data.regs u4 = 1)
    (Q := fun c' => Scr2 hp cEps.length (cellPtr m0 (m0 (lp + 1)) 0) c'.data.mem ∧ c'.data.regs u2 = cEps.length ∧ c'.data.regs u4 = 0)
    (fun c hA ⟨hu1, hu4⟩ => by
      have e1 : c.data.mem p8 = lp := hA.low p8 hp8_lt
      gsafe [cEpsInitCode, hA.hp, hu1, hu4, e1]
      exact ⟨fits_mono hfh4 (by omega), fits_mono hfh4 (by omega), fits_two_pow_le hw (by norm_num)⟩)
    (fun c hA ⟨hu1, hu4⟩ a ha => by
      have e1 : c.data.mem p8 = lp := hA.low p8 hp8_lt; gsimp [cEpsInitCode, hA.hp, hu1, hu4, e1]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    (fun c hA ⟨hu1, hu4⟩ => by
      have e1 : c.data.mem p8 = lp := hA.low p8 hp8_lt; have e2 := (hA.low lp (by omega)).trans hm_lp
      have e3 := hA.low (lp + 1) (by omega)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> gsimp [cEpsInitCode, hA.hp, hu1, hu4, e1, e2, e3, cellPtr]
      all_goals exact ite_eq_right (by omega))).mono' (Q' := fun _ c' => Inv cEps.length c')
    (fun _ h => h) (fun _ _ _ h => ⟨le_rfl, by simpa using h.1, by simpa using h.2.1, h.2.2.1, h.2.2.2⟩) le_rfl
  have hSetup := det_chain hSN hSI (ltot := 28)
  let oL := o + 28
  obtain ⟨hbr, hj, hbody⟩ := blockAt_while_parts (by simpa [emitCEpsCode, cEpsLoop] using hb.left.right) (cEpsBody_length _)
  let fCost : Nat → Nat := fun e => 8 * bits e + 154
  let tB : Nat → Nat := fun k => if h : k + 1 ≤ cEps.length then fCost (cEps[cEps.length - (k + 1)]'(by omega)) else 0
  have hB : ∀ k, ∃ gB, DetB (spec := spec) w M p (oL + 1) 111 (Inv (k + 1)) gB (fun _ c' => Inv k c') (tB k) := fun k => by
    by_cases hk : k + 1 ≤ cEps.length
    swap; · exact det_vac_of fun _ hc => hk hc.1
    let j := cEps.length - (k + 1); have hj_lt : j < cEps.length := by omega
    set e_j := cEps[j]'hj_lt; set cell_j := cellPtr m0 (m0 (lp + 1)) j; set next_j := cellPtr m0 (m0 (lp + 1)) (j + 1)
    have hnext_eq : next_j = m0 (cell_j + 1) := cellPtr_succ_right m0 j (m0 (lp + 1))
    obtain ⟨_, hcell_hp, hm_ej, hfej⟩ := hcells j hj_lt
    let bs_cur := bs0 ++ (cEps.take j).flatMap fun e => true :: BitCodec.encode e
    have hbs_next_len : bs_cur.length + 1 + (BitCodec.encode e_j).length ≤ L := by
      have hsub := take_flatMap_length_le_g (fun e => true :: BitCodec.encode e) cEps (j + 1)
      rw [take_succ_flatMap_g _ cEps j hj_lt, List.length_append, List.length_cons] at hsub
      simp only [bs_cur, List.length_append]; change bs0.length + _ + 1 + (BitCodec.encode (cEps[j]'hj_lt)).length ≤ L; omega
    obtain ⟨gT, hgT⟩ := emitTrue_det (spec := spec) (M := M) (oL + 1) hbody.left.left.left fp hp m0 q0 bs_cur hw
      (streamFits_len hSF (by omega)) (streamFits_addr hSF (by omega))
    have hS1 := det_pre (P' := Inv (k + 1)) (det_frame_hp (F := Scr2 hp (k + 1) cell_j) scr2_frame
      (hgT.mono' (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) le_rfl)) (fun _ h => ⟨h.2.1, h.2.2.1⟩)
    have hS2 := det_reassoc (det_app_scr (spec := spec) (M := M) cEpsLoadCell 7 (by simpa [cEpsBody, Nat.add_assoc] using hbody.left.left.right) w fp hp m0 q0 (bs_cur ++ [true])
      (P := fun c => Scr2 hp (k + 1) cell_j c.data.mem)
      (Q := fun c' => c'.data.regs xF = e_j ∧ Scr2 hp (k + 1) next_j c'.data.mem)
      (fun c hA ⟨_, hm1⟩ => by gsafe [cEpsLoadCell, hA.hp, hm1]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh4 (by omega), fits_mono hfh4 (by omega)⟩)
      (fun c hA _ a ha => by gsimp [cEpsLoadCell, hA.hp]; exact ite_eq_right (by omega))
      (fun c hA ⟨hm0', hm1'⟩ => by
        have ev := (hA.low cell_j (by omega)).trans hm_ej
        have enx := (hA.low (cell_j + 1) (by omega)).trans hnext_eq.symm
        exact ⟨by gsimp [cEpsLoadCell, hA.hp, hm1', ev]; rfl,
          ⟨by gsimp [cEpsLoadCell, hA.hp, hm0']; exact ite_eq_right (by omega), by gsimp [cEpsLoadCell, hA.hp, hm1', enx]⟩⟩))
    obtain ⟨gN, hgN⟩ := emitNat_det (spec := spec) (M := M) (oL + 25)
      (by simpa [cEpsBody, cEpsLoadCell, show oL + 1 + 24 = oL + 25 by omega, Nat.add_assoc] using hbody.left.right)
      fp hp e_j m0 q0 (bs_cur ++ [true]) hw hfej
      (streamFits_len hSF (by simp only [List.length_append, List.length_cons, List.length_nil]; exact hbs_next_len))
      (streamFits_addr hSF (by simp only [List.length_append, List.length_cons, List.length_nil]; exact hbs_next_len))
    have hS3 := det_frame_hp (F := Scr2 hp (k + 1) next_j) scr2_frame hgN
    have hS4 := (det_app_scr (spec := spec) (M := M) cEpsDec 5
      (by simpa [cEpsBody, cEpsLoadCell, show oL + 1 + (17 + 7 + 82) = oL + 107 by omega, Nat.add_assoc] using hbody.right) w fp hp m0 q0 ((bs_cur ++ [true]) ++ BitCodec.encode e_j)
      (P := fun c => Scr2 hp (k + 1) next_j c.data.mem)
      (Q := fun c' => Scr2 hp k next_j c'.data.mem ∧ c'.data.regs u2 = k ∧ c'.data.regs u4 = 0)
      (fun c hA ⟨hm0', _⟩ => by gsafe [cEpsDec, hA.hp, hm0', Nat.add_sub_cancel]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfcEps_len (by omega), fits_two_pow_le hw (by norm_num)⟩)
      (fun c hA _ a ha => by gsimp [cEpsDec, hA.hp]; exact ite_eq_right (by omega))
      (fun c hA ⟨hm0', hm1'⟩ => ⟨⟨by gsimp [cEpsDec, hA.hp, hm0', Nat.add_sub_cancel],
        by gsimp [cEpsDec, hA.hp, hm1']; exact ite_eq_right (by omega)⟩,
        by gsimp [cEpsDec, hA.hp, hm0', Nat.add_sub_cancel], by gsimp [cEpsDec]⟩)).mono'
      (Q' := fun _ c' => Inv k c') (fun _ h => h) (fun _ _ _ h => by
        obtain ⟨hA, hscr, hu2, hu4⟩ := h
        have hidx : cEps.length - k = j + 1 := by omega
        have hbs : (bs_cur ++ [true]) ++ BitCodec.encode e_j = bs0 ++ (cEps.take (cEps.length - k)).flatMap fun e => true :: BitCodec.encode e := by
          rw [hidx, take_succ_flatMap_g _ cEps j hj_lt]; simp [bs_cur, e_j, List.append_assoc]
        exact ⟨by omega, hbs ▸ hA, hidx.symm ▸ hscr, hu2, hu4⟩) le_rfl
    exact ⟨_, det_chain_le (det_chain (det_chain hS1 hS2 (ltot := 24)) hS3 (ltot := 106)) hS4 (ltot := 111)
      (ttot := tB k) (ht := by simp only [tB, hk, ↓reduceDIte, fCost, e_j, j]; omega)⟩
  obtain ⟨gLoop, hgLoop⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.eq u2 u4)
    Inv tB hbr hj (fun k c pc' hI => ⟨hI.1, appendSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ _ ⟨_, _, _, hu2, hu4⟩ => by simp [condHolds, hu2, hu4])
    (fun _ _ _ ⟨_, _, _, hu2, hu4⟩ => by simp [condHolds, hu2, hu4]) hB cEps.length
  obtain ⟨gF, hgF⟩ := emitFalse_det (spec := spec) (M := M) (o + 141) (by simpa [emitCEpsCode, Nat.add_assoc] using hb.right)
    fp hp m0 q0 (bs0 ++ cEps.flatMap fun e => true :: BitCodec.encode e) hw
    (streamFits_len hSF (by simp only [List.length_append]; omega)) (streamFits_addr hSF (by simp only [List.length_append]; omega))
  have hltv := loopTimeVar_list_g cEps fCost (fun e => 8 * bits e + 170) (fun e => by simp only [fCost]; omega) cEps.length le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hltv
  refine ⟨_, det_chain_le (det_chain hSetup hgLoop (ltot := 141))
    (hgF.mono' (Pre' := Inv 0) (fun _ h => by simpa only [Nat.sub_zero, List.take_length] using h.2.1)
      (fun _ _ _ ⟨hAF, _, _⟩ => by simpa [List.append_assoc] using hAF) le_rfl)
    (ltot := 158) (ht := by dsimp only [tB]; omega)⟩

set_option linter.unusedSimpArgs false in
private theorem ckIte_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (oCKI : Nat) (hb : BlockAt p oCKI (ckIteCode oCKI))
    (fp hp hb_base L rc_rem next_rc_cell r1 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 : List Bool)
    (ck? : Option (BitVec 256 × BitVec 32)) (hw : 16 ≤ w)
    (hRepr : Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base hp m0 (.opt (.prod (.base .bv256) (.base .u32))) ck? (m0 r1))
    (hSF : StreamFits w hp L) (hlen : bs0.length + (encOptChainKey ck?).length ≤ L) :
    ∃ g, DetB (spec := spec) w M p oCKI 144
      (fun c => AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u2 = m0 r1 ∧ c.data.regs u4 = 0 ∧
        Scr3 hp rc_rem next_rc_cell r1 c.data.mem) g
      (fun _ c' => AppendSt w fp hp m0 q0 (bs0 ++ encOptChainKey ck?) c' ∧
        Scr3 hp rc_rem next_rc_cell r1 c'.data.mem) 1557 := by
  obtain ⟨hbr, hj, hbSome, hbNone⟩ := blockAt_ite_parts (by simpa [ckIteCode, show oCKI + 127 = oCKI + 125 + 2 by omega, show oCKI + 144 = oCKI + (125 + 2 + 17) by omega] using hb) (ckSomeCode_length _)
  have hfh4 : Fits w (hp + 4) := fits_mono hSF.2 (by omega)
  cases ck? with
  | none =>
    have hm0 : m0 r1 = 0 := hRepr
    obtain ⟨gF, hgF⟩ := emitFalse_det (spec := spec) (M := M) (oCKI + 127) hbNone fp hp m0 q0 bs0 hw
      (streamFits_len hSF hlen) (streamFits_addr hSF (by omega))
    have hIte := det_ite_true (spec := spec) (w := w) (M := M) (p := p) (o := oCKI) (le := 125) (lt := 17) (tT := 17)
      (.eq u2 u4) (Pre := fun c => AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u2 = m0 r1 ∧ c.data.regs u4 = 0 ∧ Scr3 hp rc_rem next_rc_cell r1 c.data.mem)
      hbr hj (det_frame_hp (F := Scr3 hp rc_rem next_rc_cell r1) scr3_frame (hgF.mono' (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) le_rfl))
      (fun _ _ ⟨_, hu2, hu4, _⟩ => by simp [condHolds, hu2, hu4, hm0]) (fun _ _ ⟨hA, _, _, hscr⟩ => ⟨appendSt_goto _ hA, hscr⟩)
    exact ⟨_, (DetB.len_eq hIte (by omega)).mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩
  | some ckp =>
    rcases ckp with ⟨ck, idx⟩
    set box := m0 r1
    obtain ⟨hbox_pos, _, hbox_hp, _, _, hpair_hp, ⟨_, _, hblob_ck⟩, ⟨_, _, hblob_idx⟩⟩ := hRepr
    set pair := m0 box; let oCK := oCKI + 1
    have hl_ck := encode_bv_length ck; have hl_idx := encode_bv_length idx
    have hlen_some : bs0.length + 289 ≤ L := by simp only [encOptChainKey, List.length_cons, List.length_append, hl_ck, hl_idx] at hlen; omega
    let bs1 := bs0 ++ [true]; let bs2 := bs1 ++ BitCodec.encode ck
    have hS1 := det_app_scr (spec := spec) (M := M) ckSavePair 4 hbSome.left.left.left w fp hp m0 q0 bs0
      (P := fun c => c.data.regs u2 = box ∧ Scr3 hp rc_rem next_rc_cell r1 c.data.mem)
      (Q := fun c' => Scr4 hp rc_rem next_rc_cell r1 pair c'.data.mem)
      (fun c hA _ => by gsafe [ckSavePair, hA.hp]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh4 (by omega)⟩)
      (fun c hA _ a ha => by gsimp [ckSavePair, hA.hp]; exact ite_eq_right (by omega))
      (fun c hA ⟨hu2, hs0, hs1, hs2⟩ => by
        have hm : c.data.mem box = pair := hA.low box (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> gsimp [ckSavePair, hA.hp, hu2, hm, hs0, hs1, hs2] <;> exact ite_eq_right (by omega))
    obtain ⟨gT, hgT⟩ := emitTrue_det (spec := spec) (M := M) (oCK + 4) (by simpa [ckSomeCode, ckSavePair] using hbSome.left.left.right)
      fp hp m0 q0 bs0 hw (streamFits_len hSF (by omega)) (streamFits_addr hSF (by omega))
    have hS2 := det_frame_hp (F := Scr4 hp rc_rem next_rc_cell r1 pair) scr4_frame (hgT.mono' (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) le_rfl)
    have hbS3 : BlockAt p (oCK + 21) (ckKeyNav ++ emitRawBlobCode 8 (oCK + 25)) := by simpa [ckSomeCode, ckSavePair, Nat.add_assoc] using hbSome.left.right
    have hbS4 : BlockAt p (oCK + 72) (ckIdxNav ++ emitRawBlobCode 5 (oCK + 78)) := by simpa [ckSomeCode, ckSavePair, ckKeyNav, emitRawBlobCode_length, Nat.add_assoc] using hbSome.right
    have hKN := det_reassoc (det_app_noStore (spec := spec) (M := M) ckKeyNav 4 hbS3.left w fp hp m0 q0 bs1
      (P := fun c => Scr4 hp rc_rem next_rc_cell r1 pair c.data.mem)
      (Q := fun c' => c'.data.regs u1 = m0 pair ∧ Scr4 hp rc_rem next_rc_cell r1 pair c'.data.mem)
      (fun c hA _ => by gsafe [ckKeyNav, hA.hp]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh4 (by omega)⟩)
      (fun c hA ⟨hs0, hs1, hs2, hs3⟩ => ⟨by have hm := hA.low pair (by omega); gsimp [ckKeyNav, hA.hp, hs3, hm],
        by rw [(execs_noStore ckKeyNav c (by decide)).2]; exact ⟨hs0, hs1, hs2, hs3⟩⟩))
    obtain ⟨_, hgKR⟩ := emitRawBlob_det (spec := spec) (M := M) 8 (oCK + 25) hbS3.right fp hp hb_base (m0 pair) 32 m0 q0 bs1
      (BitCodec.encode ck) hw le_rfl (by decide) hl_ck hblob_ck (streamFits_len hSF (by simp [bs1]; omega)) (streamFits_addr hSF (by simp [bs1]; omega))
    have hIN := det_reassoc (det_app_noStore (spec := spec) (M := M) ckIdxNav 6 hbS4.left w fp hp m0 q0 bs2
      (P := fun c => Scr4 hp rc_rem next_rc_cell r1 pair c.data.mem)
      (Q := fun c' => c'.data.regs u1 = m0 (pair + 1) ∧ Scr3 hp rc_rem next_rc_cell r1 c'.data.mem)
      (fun c hA ⟨_, _, _, hs3⟩ => by gsafe [ckIdxNav, hA.hp, hs3]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh4 (by omega), fits_two_pow_le hw (by norm_num), fits_mono hfh4 (by omega)⟩)
      (fun c hA ⟨hs0, hs1, hs2, hs3⟩ => ⟨by have hm := hA.low (pair + 1) (by omega); gsimp [ckIdxNav, hA.hp, hs3, hm],
        by rw [(execs_noStore ckIdxNav c (by decide)).2]; exact ⟨hs0, hs1, hs2⟩⟩))
    obtain ⟨_, hgIR⟩ := emitRawBlob_det (spec := spec) (M := M) 5 (oCK + 78) hbS4.right fp hp hb_base (m0 (pair + 1)) 4 m0 q0 bs2
      (BitCodec.encode idx) hw (by omega) (by decide) hl_idx hblob_idx
      (streamFits_len hSF (by simp [bs2, bs1, hl_ck]; omega)) (streamFits_addr hSF (by simp [bs2, bs1, hl_ck]; omega))
    have hKR := det_frame_hp (F := Scr4 hp rc_rem next_rc_cell r1 pair) scr4_frame hgKR
    have hIR := det_frame_hp (F := Scr3 hp rc_rem next_rc_cell r1) scr3_frame hgIR
    have hSome := det_chain_le (det_chain (det_chain hS1 hS2 (ltot := 21))
      (det_chain hKN hKR (ltot := 51)) (ltot := 72))
      (det_chain hIN hIR (ltot := 53)) (ltot := 125) (ttot := 1555)
    have hIte := det_ite_false (spec := spec) (w := w) (M := M) (p := p) (o := oCKI) (le := 125) (lt := 17) (tE := 1555)
      (.eq u2 u4) (Pre := fun c => AppendSt w fp hp m0 q0 bs0 c ∧ c.data.regs u2 = box ∧ c.data.regs u4 = 0 ∧ Scr3 hp rc_rem next_rc_cell r1 c.data.mem)
      hbr hj hSome (fun _ _ ⟨_, hu2, hu4, _⟩ => by simp [condHolds, hu2, hu4]; omega)
      (fun _ _ ⟨hA, hu2, _, hscr⟩ => ⟨appendSt_goto _ hA, hu2, hscr⟩)
    refine ⟨_, (DetB.len_eq hIte (by omega)).mono' (fun _ h => h) (fun _ _ _ ⟨hA', hscr⟩ => ?_) (by omega)⟩
    exact ⟨by simpa [bs2, bs1, encOptChainKey, List.append_assoc] using appendSt_goto (oCKI + (125 + 2 + 17)) hA', hscr⟩

set_option linter.unusedSimpArgs false in
private theorem mkSection_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (oMS : Nat) (hb : BlockAt p oMS (mkSectionCode oMS))
    (fp hp hb_base L rc_rem next_rc_cell r1 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 : List Bool)
    (mks : List (BitVec 256 × BitVec 32)) (hw : 16 ≤ w) (hr1_hp : r1 + 2 ≤ hp)
    (hRepr : Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base hp m0 (.list (.prod (.base .bv256) (.base .u32))) mks (m0 (r1 + 1)))
    (hSF : StreamFits w hp L) (hlen : bs0.length + ((mks.flatMap fun mk => true :: encMkPair mk).length + 1) ≤ L) :
    ∃ g, DetB (spec := spec) w M p oMS 184
      (fun c => AppendSt w fp hp m0 q0 bs0 c ∧ Scr3 hp rc_rem next_rc_cell r1 c.data.mem) g
      (fun _ c' => AppendSt w fp hp m0 q0 (bs0 ++ ((mks.flatMap fun mk => true :: encMkPair mk) ++ [false])) c' ∧
        Scr2 hp rc_rem next_rc_cell c'.data.mem) (31 + 1700 * mks.length) := by
  set mks_lp := m0 (r1 + 1); obtain ⟨_, _, hmks_hp, hm_mklen, hfmks_len, hcells⟩ := hRepr
  have hfh4 : Fits w (hp + 4) := fits_mono hSF.2 (by omega)
  let Inv (rem : Nat) (c : RAMCfg numRegs) : Prop :=
    rem ≤ mks.length ∧ AppendSt w fp hp m0 q0 (bs0 ++ (mks.take (mks.length - rem)).flatMap fun mk => true :: encMkPair mk) c ∧
    Scr4 hp rc_rem next_rc_cell rem (cellPtr m0 (m0 (mks_lp + 1)) (mks.length - rem)) c.data.mem ∧
    c.data.regs u2 = rem ∧ c.data.regs u4 = 0
  have hSet := (det_app_scr (spec := spec) (M := M) mkSetup 13 hb.left.left w fp hp m0 q0 bs0
    (P := fun c => Scr3 hp rc_rem next_rc_cell r1 c.data.mem)
    (Q := fun c' => Scr4 hp rc_rem next_rc_cell mks.length (cellPtr m0 (m0 (mks_lp + 1)) 0) c'.data.mem ∧
      c'.data.regs u2 = mks.length ∧ c'.data.regs u4 = 0)
    (fun c hA ⟨_, _, hs2⟩ => by
      have e1 : c.data.mem (r1 + 1) = mks_lp := hA.low (r1 + 1) (by omega); gsafe [mkSetup, hA.hp, hs2, e1]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh4 (by omega), fits_two_pow_le hw (by norm_num),
        fits_mono hfh4 (by omega), fits_mono hfh4 (by omega), fits_mono hfh4 (by omega), fits_two_pow_le hw (by norm_num)⟩)
    (fun c hA ⟨_, _, hs2⟩ a ha => by
      have e1 : c.data.mem (r1 + 1) = mks_lp := hA.low (r1 + 1) (by omega); gsimp [mkSetup, hA.hp, hs2, e1]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    (fun c hA ⟨hs0, hs1, hs2⟩ => by
      have e1 : c.data.mem (r1 + 1) = mks_lp := hA.low (r1 + 1) (by omega)
      have e2 := (hA.low mks_lp (by omega)).trans hm_mklen
      have e3 := hA.low (mks_lp + 1) (by omega)
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> gsimp [mkSetup, hA.hp, hs0, hs1, hs2, e1, e2, e3, cellPtr]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · exact ite_eq_right (by omega)
      · exact ite_eq_right (by omega))).mono' (Q' := fun _ c' => Inv mks.length c')
    (fun _ h => h) (fun _ _ _ h => ⟨le_rfl, by simpa using h.1, by simpa using h.2.1, h.2.2.1, h.2.2.2⟩) le_rfl
  let oML := oMS + 13; let oMB := oML + 1
  obtain ⟨hbr, hj, hbody⟩ := blockAt_while_parts (by simpa [mkSectionCode, mkSetup, mkLoop] using hb.left.right) (mkBody_length _)
  let tB : Nat → Nat := fun k => if _ : k + 1 ≤ mks.length then 1644 else 0
  have hB : ∀ k, ∃ gB, DetB (spec := spec) w M p oMB 152 (Inv (k + 1)) gB (fun _ c' => Inv k c') (tB k) := fun k => by
    by_cases hk : k + 1 ≤ mks.length
    swap; · exact det_vac_of fun _ hc => hk hc.1
    let j := mks.length - (k + 1); have hj_lt : j < mks.length := by omega
    set mk_j := mks[j]'hj_lt; set sd_j := mk_j.1; set ctr_j := mk_j.2
    set cell_j := cellPtr m0 (m0 (mks_lp + 1)) j; set next_j := cellPtr m0 (m0 (mks_lp + 1)) (j + 1)
    have hnext_eq : next_j = m0 (cell_j + 1) := cellPtr_succ_right m0 j (m0 (mks_lp + 1))
    obtain ⟨_, hcell_hp, _, _, hpair_hp, ⟨_, _, hblob_sd⟩, ⟨_, _, hblob_ctr⟩⟩ := hcells j hj_lt
    set pair_j := m0 cell_j; have hl_ctr := encode_bv_length ctr_j
    let bs_cur := bs0 ++ (mks.take j).flatMap fun mk => true :: encMkPair mk
    have hbs_mk_len : bs_cur.length + 322 ≤ L := by
      have hsub := take_flatMap_length_le_g (fun mk => true :: encMkPair mk) mks (j + 1)
      rw [take_succ_flatMap_g _ mks j hj_lt, List.length_append, List.length_cons, encMkPair_length] at hsub
      simp only [bs_cur, List.length_append]; omega
    let bs1 := bs_cur ++ [true]; let bs2 := bs1 ++ BitCodec.encode (keyToBytes32 sd_j)
    have hbs2_len : bs2.length = bs_cur.length + 290 := by
      have hk32 : (keyToBytes32 sd_j).length = 32 := by unfold keyToBytes32; rw [List.length_ofFn]
      simp only [bs2, bs1, List.length_append, List.length_cons, List.length_nil, encode_eq_fl, fl_length, hk32]
    obtain ⟨_, hgT⟩ := emitTrue_det (spec := spec) (M := M) oMB hbody.left.left.left.left.left fp hp m0 q0 bs_cur hw
      (streamFits_len hSF (by omega)) (streamFits_addr hSF (by omega))
    have hM1 := det_pre (P' := Inv (k + 1)) (det_frame_hp (F := Scr4 hp rc_rem next_rc_cell (k + 1) cell_j) scr4_frame
      (hgT.mono' (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) le_rfl)) (fun _ h => ⟨h.2.1, h.2.2.1⟩)
    have hM2 := det_reassoc (det_app_noStore (spec := spec) (M := M) mkSeedNav 5 (by simpa [mkBody] using hbody.left.left.left.left.right) w fp hp m0 q0 bs1
      (P := fun c => Scr4 hp rc_rem next_rc_cell (k + 1) cell_j c.data.mem)
      (Q := fun c' => c'.data.regs u1 = m0 pair_j ∧ Scr4 hp rc_rem next_rc_cell (k + 1) cell_j c'.data.mem)
      (fun c hA _ => by gsafe [mkSeedNav, hA.hp]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh4 (by omega)⟩)
      (fun c hA ⟨hs0, hs1, hs2, hs3⟩ => ⟨by
        have e1 : c.data.mem cell_j = pair_j := hA.low cell_j (by omega); have e2 := hA.low pair_j (by omega)
        gsimp [mkSeedNav, hA.hp, hs3, e1, e2], by rw [(execs_noStore mkSeedNav c (by decide)).2]; exact ⟨hs0, hs1, hs2, hs3⟩⟩))
    obtain ⟨_, hgF256⟩ := emitFramedBv256_det (spec := spec) (M := M) (oMB + 22)
      (by simpa [mkBody, mkSeedNav, Nat.add_assoc] using hbody.left.left.left.right) fp hp hb_base (m0 pair_j) m0 q0 bs1 sd_j hw hblob_sd
      (streamFits_len hSF (by simp [bs1]; omega)) (streamFits_addr hSF (by simp [bs1]; omega))
    have hM3 := det_frame_hp (F := Scr4 hp rc_rem next_rc_cell (k + 1) cell_j) scr4_frame hgF256
    have hM4 := det_reassoc (det_app_scr (spec := spec) (M := M) mkCtrNav 10
      (by simpa [mkBody, mkSeedNav, emitFramedBv256Code_length, Nat.add_assoc] using hbody.left.left.right) w fp hp m0 q0 bs2
      (P := fun c => Scr4 hp rc_rem next_rc_cell (k + 1) cell_j c.data.mem)
      (Q := fun c' => c'.data.regs u1 = m0 (pair_j + 1) ∧ Scr4 hp rc_rem next_rc_cell (k + 1) next_j c'.data.mem)
      (fun c hA ⟨_, _, _, hs3⟩ => by
        have e1 : c.data.mem cell_j = pair_j := hA.low cell_j (by omega); gsafe [mkCtrNav, hA.hp, hs3, e1]
        exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh4 (by omega), fits_two_pow_le hw (by norm_num),
          fits_mono hfh4 (by omega), fits_mono hfh4 (by omega)⟩)
      (fun c hA _ a ha => by gsimp [mkCtrNav, hA.hp]; exact ite_eq_right (by omega))
      (fun c hA ⟨hs0, hs1, hs2, hs3⟩ => by
        have e1 : c.data.mem cell_j = pair_j := hA.low cell_j (by omega)
        have e2 := (hA.low (cell_j + 1) (by omega)).trans hnext_eq.symm
        have e3 := hA.low (pair_j + 1) (by omega)
        refine ⟨by gsimp [mkCtrNav, hA.hp, hs3, e1, e2, e3]; exact ite_eq_right (by omega), ⟨?_, ?_, ?_, ?_⟩⟩
        all_goals gsimp [mkCtrNav, hA.hp, hs0, hs1, hs2, hs3, e1, e2, e3]
        all_goals exact ite_eq_right (by omega)))
    obtain ⟨_, hgR5⟩ := emitRawBlob_det (spec := spec) (M := M) 5 (oMB + 98)
      (by simpa [mkBody, mkSeedNav, mkCtrNav, emitFramedBv256Code_length, Nat.add_assoc] using hbody.left.right)
      fp hp hb_base (m0 (pair_j + 1)) 4 m0 q0 bs2 (BitCodec.encode ctr_j) hw (by omega) (by decide) hl_ctr hblob_ctr
      (streamFits_len hSF (by rw [hbs2_len]; omega)) (streamFits_addr hSF (by rw [hbs2_len]; omega))
    have hM5 := det_frame_hp (F := Scr4 hp rc_rem next_rc_cell (k + 1) next_j) scr4_frame hgR5
    have hM6 := (det_app_scr (spec := spec) (M := M) mkDec 7
      (by simpa [mkBody, mkSeedNav, mkCtrNav, emitFramedBv256Code_length, emitRawBlobCode_length, Nat.add_assoc] using hbody.right) w fp hp m0 q0 (bs2 ++ BitCodec.encode ctr_j)
      (P := fun c => Scr4 hp rc_rem next_rc_cell (k + 1) next_j c.data.mem)
      (Q := fun c' => Scr4 hp rc_rem next_rc_cell k next_j c'.data.mem ∧ c'.data.regs u2 = k ∧ c'.data.regs u4 = 0)
      (fun c hA ⟨_, _, hs2, _⟩ => by
        gsafe [mkDec, hA.hp, hs2, Nat.add_sub_cancel]
        exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh4 (by omega), fits_two_pow_le hw (by norm_num),
          fits_mono hfmks_len (by omega), fits_two_pow_le hw (by norm_num)⟩)
      (fun c hA _ a ha => by gsimp [mkDec, hA.hp]; exact ite_eq_right (by omega))
      (fun c hA ⟨hs0, hs1, hs2, hs3⟩ => by
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> gsimp [mkDec, hA.hp, hs0, hs1, hs2, hs3, Nat.add_sub_cancel]
        all_goals exact ite_eq_right (by omega))).mono'
      (Q' := fun _ c' => Inv k c') (fun _ h => h) (fun _ _ _ h => by
        obtain ⟨hA, hscr, hu2, hu4⟩ := h
        have hidx : mks.length - k = j + 1 := by omega
        have hbs : bs2 ++ BitCodec.encode ctr_j = bs0 ++ (mks.take (mks.length - k)).flatMap fun mk => true :: encMkPair mk := by
          rw [hidx, take_succ_flatMap_g _ mks j hj_lt]; simp [bs2, bs1, bs_cur, encMkPair, sd_j, ctr_j, mk_j, List.append_assoc]
        exact ⟨by omega, hbs ▸ hA, hidx.symm ▸ hscr, hu2, hu4⟩) le_rfl
    exact ⟨_, det_chain_le (det_chain (det_chain (det_chain (det_chain hM1 hM2 (ltot := 22)) hM3 (ltot := 88)) hM4 (ltot := 98)) hM5 (ltot := 145)) hM6 (ltot := 152)
      (ttot := tB k) (ht := by simp only [tB, hk, ↓reduceDIte]; omega)⟩
  obtain ⟨_, hgLoop⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.eq u2 u4)
    Inv tB hbr hj (fun k c pc' hI => ⟨hI.1, appendSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ _ ⟨_, _, _, hu2, hu4⟩ => by simp [condHolds, hu2, hu4])
    (fun _ _ _ ⟨_, _, _, hu2, hu4⟩ => by simp [condHolds, hu2, hu4]) hB mks.length
  obtain ⟨_, hgF⟩ := emitFalse_det (spec := spec) (M := M) (oMS + 167) (by simpa [mkSectionCode, mkSetup, Nat.add_assoc] using hb.right)
    fp hp m0 q0 (bs0 ++ mks.flatMap fun mk => true :: encMkPair mk) hw
    (streamFits_len hSF (by simp only [List.length_append]; omega)) (streamFits_addr hSF (by simp only [List.length_append]; omega))
  have hltv := loopTimeVar_list_g mks (fun _ => 1644) (fun _ => 1700) (fun _ => by omega) mks.length le_rfl
  simp only [Nat.sub_self, List.drop_zero, map_const_sum] at hltv
  exact ⟨_, det_chain_le (det_chain hSet hgLoop (ltot := 167))
    ((det_frame_hp (F := Scr2 hp rc_rem next_rc_cell) scr2_frame (hgF.mono' (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) le_rfl)).mono'
      (Pre' := Inv 0) (fun _ h => ⟨by simpa only [Nat.sub_zero, List.take_length] using h.2.1, h.2.2.1.1, h.2.2.1.2.1⟩)
      (fun _ _ _ ⟨hAF, hscr⟩ => ⟨by simpa [List.append_assoc] using hAF, hscr⟩) le_rfl)
    (ltot := 184) (ht := by dsimp only [tB]; omega)⟩

set_option linter.unusedSimpArgs false in
private theorem emitRecvChains_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o dst : Nat) (hb : BlockAt p o (emitRecvChainsCode dst o))
    (fp hp hb_base L : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 : List Bool)
    (rcs : List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (hw : 16 ≤ w) (hslot : fp + (dst + 1) < hp)
    (hsp_lt : ∀ j ≤ 10, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp)
    (hRepr : Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base hp m0 (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))) rcs
      (m0 (spinePtr m0 (m0 (fp + (dst + 1))) 10)))
    (hSF : StreamFits w hp L)
    (hlen : bs0.length + (((rcs.take 5).flatMap fun rc => true :: encRecvChainVal rc).length + 1) ≤ L) :
    ∃ g, DetB (spec := spec) w M p o 468 (AppendSt w fp hp m0 q0 bs0) g
      (fun _ c' => AppendSt w fp hp m0 q0 (bs0 ++ (((rcs.take 5).flatMap fun rc => true :: encRecvChainVal rc) ++ [false])) c')
      (60 + ((rcs.take 5).map fun x => 3200 + 1700 * x.2.2.length).sum) := by
  set p10 := spinePtr m0 (m0 (fp + (dst + 1))) 10; set lp := m0 p10
  obtain ⟨_, _, hlp_hp, hm_lp, hfrcs_len, hcells⟩ := hRepr
  have hp10_lt : p10 < hp := by have := hsp_lt 10 le_rfl; omega
  have hfh4 : Fits w (hp + 4) := fits_mono hSF.2 (by omega)
  let rcs5 := rcs.take 5
  have hrcs5_len : rcs5.length = rcs.length - (rcs.length - 5) := by simp only [rcs5, List.length_take]; omega
  let Inv (rem : Nat) (c : RAMCfg numRegs) : Prop :=
    rem ≤ rcs5.length ∧ AppendSt w fp hp m0 q0 (bs0 ++ (rcs5.take (rcs5.length - rem)).flatMap fun rc => true :: encRecvChainVal rc) c ∧
    Scr2 hp rem (cellPtr m0 (m0 (lp + 1)) (rcs5.length - rem)) c.data.mem ∧ c.data.regs u2 = rem ∧ c.data.regs u4 = 0
  have hSN := navSpine_det (spec := spec) (M := M) o dst 10 hb.left.left.left fp hp m0 q0 bs0 hw hslot
    (fun j hj => hsp_lt j (by omega)) (fits_mono hfh4 (by omega))
  have hSI := (det_app_scr (spec := spec) (M := M) rcInitCode 11 (by simpa [rcSetup] using hb.left.left.right) w fp hp m0 q0 bs0
    (P := fun c => c.data.regs u1 = p10 ∧ c.data.regs u4 = 1)
    (Q := fun c' => Scr2 hp rcs5.length (cellPtr m0 (m0 (lp + 1)) 0) c'.data.mem ∧ c'.data.regs u2 = rcs5.length ∧ c'.data.regs u4 = 0)
    (fun c hA ⟨hu1, hu4⟩ => by
      have e1 : c.data.mem p10 = lp := hA.low p10 hp10_lt; have e2 := (hA.low lp (by omega)).trans hm_lp
      gsafe [rcInitCode, hA.hp, hu1, hu4, e1, e2]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfrcs_len (by omega), fits_mono hfrcs_len (by omega),
        fits_mono hfh4 (by omega), fits_mono hfh4 (by omega), fits_two_pow_le hw (by norm_num)⟩)
    (fun c hA ⟨hu1, hu4⟩ a ha => by
      have e1 : c.data.mem p10 = lp := hA.low p10 hp10_lt; gsimp [rcInitCode, hA.hp, hu1, hu4, e1]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    (fun c hA ⟨hu1, hu4⟩ => by
      have e1 : c.data.mem p10 = lp := hA.low p10 hp10_lt; have e2 := (hA.low lp (by omega)).trans hm_lp
      have e3 := hA.low (lp + 1) (by omega)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> gsimp [rcInitCode, hA.hp, hu1, hu4, e1, e2, e3, hrcs5_len, cellPtr]
      all_goals exact ite_eq_right (by omega))).mono' (Q' := fun _ c' => Inv rcs5.length c')
    (fun _ h => h) (fun _ _ _ h => ⟨le_rfl, by simpa using h.1, by simpa using h.2.1, h.2.2.1, h.2.2.2⟩) le_rfl
  have hSetup := det_chain hSN hSI (ltot := 35)
  let oL := o + 35; let oRB := oL + 1
  obtain ⟨hbr, hj, hbody⟩ := blockAt_while_parts (by simpa [emitRecvChainsCode, rcLoop] using hb.left.right) (rcBody_length _)
  let fRC : (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote → Nat := fun x => 2977 + 1700 * x.2.2.length
  let tB : Nat → Nat := fun k => if h : k + 1 ≤ rcs5.length then fRC (rcs5[rcs5.length - (k + 1)]'(by omega)) else 0
  have hB : ∀ k, ∃ gB, DetB (spec := spec) w M p oRB 414 (Inv (k + 1)) gB (fun _ c' => Inv k c') (tB k) := fun k => by
    by_cases hk : k + 1 ≤ rcs5.length
    swap; · exact det_vac_of fun _ hc => hk hc.1
    let j := rcs5.length - (k + 1)
    have hj5 : j < rcs5.length := by omega
    have hj_rcs : j < rcs.length := by omega
    have helem : rcs5[j]'hj5 = rcs[j]'hj_rcs := List.getElem_take
    set rc_j := rcs[j]'hj_rcs; set srk_j := rc_j.1; set ck_j := rc_j.2.1; set mks_j := rc_j.2.2
    set cell_j := cellPtr m0 (m0 (lp + 1)) j; set next_j := cellPtr m0 (m0 (lp + 1)) (j + 1)
    have hnext_eq : next_j = m0 (cell_j + 1) := cellPtr_succ_right m0 j (m0 (lp + 1))
    obtain ⟨_, hcell_hp, _, _, hrc_hp, ⟨_, _, hblob_srk⟩, _, _, hr1_hp, hRepr_ck, hRepr_mks⟩ := hcells j hj_rcs
    set rc_ptr := m0 cell_j; set r1 := m0 (rc_ptr + 1); have hl_srk := encode_publicKey_len srk_j
    let bs_cur := bs0 ++ (rcs5.take j).flatMap fun rc => true :: encRecvChainVal rc
    have hbs_rc_len : bs_cur.length + (1 + (encRecvChainVal rc_j).length) ≤ L := by
      have hsub := take_flatMap_length_le_g (fun rc => true :: encRecvChainVal rc) rcs5 (j + 1)
      rw [take_succ_flatMap_g _ rcs5 j hj5, helem, List.length_append, List.length_cons] at hsub
      simp only [bs_cur, rcs5, List.length_append] at hsub ⊢; omega
    have henc_rc_len : (encRecvChainVal rc_j).length =
        256 + (encOptChainKey ck_j).length + ((mks_j.flatMap fun mk => true :: encMkPair mk).length + 1) := by
      simp only [encRecvChainVal, List.length_append, List.length_cons, List.length_nil]
      change (BitCodec.encode srk_j).length + ((encOptChainKey ck_j).length + ((mks_j.flatMap fun mk => true :: encMkPair mk).length + 1)) = _
      rw [hl_srk]; omega
    let bs1 := bs_cur ++ [true]; let bs2 := bs1 ++ BitCodec.encode srk_j; let bs3 := bs2 ++ encOptChainKey ck_j
    let bs4 := bs3 ++ ((mks_j.flatMap fun mk => true :: encMkPair mk) ++ [false])
    obtain ⟨_, hgT⟩ := emitTrue_det (spec := spec) (M := M) oRB hbody.left.left.left.left.left.left fp hp m0 q0 bs_cur hw
      (streamFits_len hSF (by omega)) (streamFits_addr hSF (by omega))
    have hR1 := det_pre (P' := Inv (k + 1)) (det_frame_hp (F := Scr2 hp (k + 1) cell_j) scr2_frame
      (hgT.mono' (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) le_rfl)) (fun _ h => ⟨h.2.1, h.2.2.1⟩)
    have hR2 := det_reassoc (det_app_scr (spec := spec) (M := M) rcHeadNav 12 (by simpa [rcBody] using hbody.left.left.left.left.left.right) w fp hp m0 q0 bs1
      (P := fun c => Scr2 hp (k + 1) cell_j c.data.mem)
      (Q := fun c' => c'.data.regs u1 = m0 rc_ptr ∧ Scr3 hp (k + 1) next_j r1 c'.data.mem)
      (fun c hA ⟨_, hs1⟩ => by
        have e1 : c.data.mem cell_j = rc_ptr := hA.low cell_j (by omega); gsafe [rcHeadNav, hA.hp, hs1, e1]
        exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh4 (by omega), fits_mono hfh4 (by omega),
          fits_mono hfh4 (by omega), fits_mono hfh4 (by omega)⟩)
      (fun c hA _ a ha => by gsimp [rcHeadNav, hA.hp]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      (fun c hA ⟨hs0, hs1⟩ => by
        have e1 : c.data.mem cell_j = rc_ptr := hA.low cell_j (by omega)
        have e2 := (hA.low (cell_j + 1) (by omega)).trans hnext_eq.symm
        have e3 := hA.low rc_ptr (by omega); have e4 : c.data.mem (rc_ptr + 1) = r1 := hA.low (rc_ptr + 1) (by omega)
        refine ⟨by gsimp [rcHeadNav, hA.hp, hs1, e1, e2, e3, e4]; exact ite_eq_right (by omega), ⟨?_, ?_, ?_⟩⟩
        all_goals gsimp [rcHeadNav, hA.hp, hs0, hs1, e1, e2, e3, e4]
        · rw [ite_eq_right (by omega)]; exact ite_eq_right (by omega)
        · exact ite_eq_right (by omega)
        · exact ite_eq_right (by omega)))
    obtain ⟨_, hgSrk⟩ := emitRawBlob_det (spec := spec) (M := M) 8 (oRB + 29)
      (by simpa [rcBody, rcHeadNav, Nat.add_assoc] using hbody.left.left.left.left.right)
      fp hp hb_base (m0 rc_ptr) 32 m0 q0 bs1 (BitCodec.encode srk_j) hw le_rfl (by decide) hl_srk hblob_srk
      (streamFits_len hSF (by simp [bs1]; omega)) (streamFits_addr hSF (by simp [bs1]; omega))
    have hR3 := det_frame_hp (F := Scr3 hp (k + 1) next_j r1) scr3_frame hgSrk
    have hR4 := (det_app_noStore (spec := spec) (M := M) ckLoadCode 5
      (by simpa [rcBody, rcHeadNav, emitRawBlobCode_length, Nat.add_assoc] using hbody.left.left.left.right) w fp hp m0 q0 bs2
      (P := fun c => Scr3 hp (k + 1) next_j r1 c.data.mem)
      (Q := fun c' => c'.data.regs u2 = m0 r1 ∧ c'.data.regs u4 = 0 ∧ Scr3 hp (k + 1) next_j r1 c'.data.mem)
      (fun c hA _ => by gsafe [ckLoadCode, hA.hp]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh4 (by omega), fits_two_pow_le hw (by norm_num)⟩)
      (fun c hA ⟨hs0, hs1, hs2⟩ => ⟨by have hm := hA.low r1 (by omega); gsimp [ckLoadCode, hA.hp, hs2, hm],
        by gsimp [ckLoadCode], by rw [(execs_noStore ckLoadCode c (by decide)).2]; exact ⟨hs0, hs1, hs2⟩⟩))
    obtain ⟨_, hgCK⟩ := ckIte_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oRB + 81)
      (by simpa [rcBody, rcHeadNav, ckLoadCode, emitRawBlobCode_length, Nat.add_assoc] using hbody.left.left.right)
      fp hp hb_base L (k + 1) next_j r1 m0 q0 bs2 ck_j hw hRepr_ck hSF
      (by simp only [bs2, bs1, List.length_append, List.length_cons, List.length_nil, hl_srk]; omega)
    obtain ⟨_, hgMK⟩ := mkSection_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oRB + 225)
      (by simpa [rcBody, rcHeadNav, ckLoadCode, emitRawBlobCode_length, ckIteCode_length, Nat.add_assoc] using hbody.left.right)
      fp hp hb_base L (k + 1) next_j r1 m0 q0 bs3 mks_j hw hr1_hp hRepr_mks hSF
      (by simp only [bs3, bs2, bs1, List.length_append, List.length_cons, List.length_nil, hl_srk]; omega)
    have hR7 := (det_app_scr (spec := spec) (M := M) cEpsDec 5
      (by simpa [rcBody, rcHeadNav, ckLoadCode, emitRawBlobCode_length, ckIteCode_length, mkSectionCode_length, Nat.add_assoc] using hbody.right) w fp hp m0 q0 bs4
      (P := fun c => Scr2 hp (k + 1) next_j c.data.mem)
      (Q := fun c' => Scr2 hp k next_j c'.data.mem ∧ c'.data.regs u2 = k ∧ c'.data.regs u4 = 0)
      (fun c hA ⟨hs0, _⟩ => by gsafe [cEpsDec, hA.hp, hs0, Nat.add_sub_cancel]; exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by omega), fits_two_pow_le hw (by norm_num)⟩)
      (fun c hA _ a ha => by gsimp [cEpsDec, hA.hp]; exact ite_eq_right (by omega))
      (fun c hA ⟨hs0, hs1⟩ => ⟨⟨by gsimp [cEpsDec, hA.hp, hs0, Nat.add_sub_cancel],
        by gsimp [cEpsDec, hA.hp, hs1]; exact ite_eq_right (by omega)⟩,
        by gsimp [cEpsDec, hA.hp, hs0, Nat.add_sub_cancel], by gsimp [cEpsDec]⟩)).mono'
      (Q' := fun _ c' => Inv k c') (fun _ h => h) (fun _ _ _ h => by
        obtain ⟨hA, hscr, hu2, hu4⟩ := h
        have hidx : rcs5.length - k = j + 1 := by omega
        have hbs : bs4 = bs0 ++ (rcs5.take (rcs5.length - k)).flatMap fun rc => true :: encRecvChainVal rc := by
          rw [hidx, take_succ_flatMap_g _ rcs5 j hj5, helem]; simp [bs4, bs3, bs2, bs1, bs_cur, encRecvChainVal, srk_j, ck_j, mks_j, rc_j, List.append_assoc]
        exact ⟨by omega, hbs ▸ hA, hidx.symm ▸ hscr, hu2, hu4⟩) le_rfl
    exact ⟨_, det_chain_le (det_chain (det_chain (det_chain (det_chain (det_chain hR1 hR2 (ltot := 29)) hR3 (ltot := 76)) hR4 (ltot := 81)) hgCK (ltot := 225)) hgMK (ltot := 409)) hR7
      (ltot := 414) (ttot := tB k) (ht := by
        have helem' : rcs5[rcs5.length - (k + 1)]'(by omega) = rc_j := helem
        simp only [tB, hk, ↓reduceDIte, helem', fRC, mks_j]; omega)⟩
  obtain ⟨_, hgLoop⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.eq u2 u4)
    Inv tB hbr hj (fun k c pc' hI => ⟨hI.1, appendSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ _ ⟨_, _, _, hu2, hu4⟩ => by simp [condHolds, hu2, hu4])
    (fun _ _ _ ⟨_, _, _, hu2, hu4⟩ => by simp [condHolds, hu2, hu4]) hB rcs5.length
  obtain ⟨_, hgF⟩ := emitFalse_det (spec := spec) (M := M) (o + 451) (by simpa [emitRecvChainsCode, Nat.add_assoc] using hb.right)
    fp hp m0 q0 (bs0 ++ rcs5.flatMap fun rc => true :: encRecvChainVal rc) hw
    (streamFits_len hSF (by simp only [rcs5, List.length_append]; omega)) (streamFits_addr hSF (by simp only [rcs5, List.length_append]; omega))
  have hltv := loopTimeVar_list_g rcs5 fRC (fun x => 3200 + 1700 * x.2.2.length) (fun x => by simp only [fRC]; omega) rcs5.length le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hltv
  exact ⟨_, det_chain_le (det_chain hSetup hgLoop (ltot := 451))
    (hgF.mono' (Pre' := Inv 0) (fun _ h => by simpa only [Nat.sub_zero, List.take_length] using h.2.1)
      (fun _ _ _ ⟨hAF, _, _⟩ => by simpa [List.append_assoc] using hAF) le_rfl)
    (ltot := 468) (ht := by dsimp only [tB, rcs5] at hltv ⊢; omega)⟩

end JoinStages8to12

/-! ## 8. Full `ghostStateJoinFin` assembly, zero wide bits, `GenOK`, and `InlineTbl` -/

section JoinFin

@[expose] def ghostStateJoinFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  appendSetupCode w ++ emitSpineBoolCode dst 0 ++ emitSpineBlobCode dst 1 5 (oF + 34) ++
  emitSpineBlobCode dst 2 8 (oF + 88) ++ emitRemIdCode dst (oF + 144) ++
  emitSpineBlobCode dst 4 8 (oF + 241) ++ emitSpineBlobCode dst 5 5 (oF + 301) ++
  emitScCode dst (oF + 363) ++ emitRecvChainsCode dst (oF + 632) ++ emitSpineBoolCode dst 6 ++
  emitPqStCode dst (oF + 1133) ++ emitEpCode dst (oF + 1219) ++ emitCEpsCode dst (oF + 1320) ++
  appendFinCode dst

@[simp] theorem ghostStateJoinFin_length (w dst oF : Nat) : (ghostStateJoinFin w dst oF).length = 1490 := by
  simp [ghostStateJoinFin]

set_option linter.unusedSimpArgs false in
theorem ghostStateJoinFin_det {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (parts : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hb_base dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hb : BlockAt p oF (ghostStateJoinFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 1490
      (fun c =>
        (0 < hb_base ∧ c.data.regs regFp + dst + room ≤ hb_base ∧
          hb_base ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + ghostJoinExtra parts)) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base (c.data.regs regHp) c.data.mem
          (ghostPartsT (ℓ := ℓ) (Pt := Pt)) parts (c.data.mem (c.data.regs regFp + (dst + 1))))
      g
      (fun c c' => c'.queries = c.queries ∧
        FinPost w (@sEnc (atomicSig ℓ Pt) _) (GhostStT (ℓ := ℓ) (Pt := Pt)) hb_base dst
          (ghostJoinExtra parts) ((atomicPureOps ℓ Pt).eval .ghostStateJoin parts) c c')
      (ghostJoinExtra parts) := by
  have hb14 : BlockAt p (oF + 1478) (appendFinCode dst) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.right
  have hb13 : BlockAt p (oF + 1320) (emitCEpsCode dst (oF + 1320)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.right
  have hb12 : BlockAt p (oF + 1219) (emitEpCode dst (oF + 1219)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.right
  have hb11 : BlockAt p (oF + 1133) (emitPqStCode dst (oF + 1133)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.right
  have hb10 : BlockAt p (oF + 1100) (emitSpineBoolCode dst 6) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.right
  have hb9 : BlockAt p (oF + 632) (emitRecvChainsCode dst (oF + 632)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.left.right
  have hb8 : BlockAt p (oF + 363) (emitScCode dst (oF + 363)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.left.left.right
  have hb7 : BlockAt p (oF + 301) (emitSpineBlobCode dst 5 5 (oF + 301)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.right
  have hb6 : BlockAt p (oF + 241) (emitSpineBlobCode dst 4 8 (oF + 241)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.right
  have hb5 : BlockAt p (oF + 144) (emitRemIdCode dst (oF + 144)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.left.right
  have hb4 : BlockAt p (oF + 88) (emitSpineBlobCode dst 2 8 (oF + 88)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.left.left.right
  have hb3 : BlockAt p (oF + 34) (emitSpineBlobCode dst 1 5 (oF + 34)) := by simpa [ghostStateJoinFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.left.left.left.right
  have hb2 : BlockAt p (oF + 13) (emitSpineBoolCode dst 0) := by simpa [ghostStateJoinFin] using hb.left.left.left.left.left.left.left.left.left.left.left.left.right
  have hb1 : BlockAt p oF (appendSetupCode w) := hb.left.left.left.left.left.left.left.left.left.left.left.left.left
  refine det_param _ (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem))
    (fun ⟨q0, fp, hp, m0⟩ c =>
      ((0 < hb_base ∧ fp + dst + room ≤ hb_base ∧ hb_base ≤ hp ∧ Fits w (hp + ghostJoinExtra parts)) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base hp m0 (ghostPartsT (ℓ := ℓ) (Pt := Pt)) parts (m0 (fp + (dst + 1)))) ∧
      c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0) _
    (fun c ⟨h1, hR⟩ => ⟨⟨h1, hR⟩, rfl, rfl, rfl, rfl⟩) fun ⟨q0, fp, hp, m0⟩ => ?_
  by_cases hV : (0 < hb_base ∧ fp + dst + room ≤ hb_base ∧ hb_base ≤ hp ∧ Fits w (hp + ghostJoinExtra parts)) ∧
      Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base hp m0 (ghostPartsT (ℓ := ℓ) (Pt := Pt)) parts (m0 (fp + (dst + 1)))
  swap; · exact det_vac_of fun _ hc => hV hc.1
  obtain ⟨⟨_, hwin, hbh, hfit⟩, hRepr⟩ := hV
  have henc_parts := encode_ghostJoinEval parts; have hL_pos := ghostJoin_len_pos parts; have hL_le := ghostJoin_len_le_extra parts
  rcases parts with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  simp only at henc_parts
  set bs_target := BitCodec.encode (ghostJoinEval (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))))
  set L := bs_target.length
  have hSF : StreamFits w hp L := ⟨fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
  have hslot : fp + (dst + 1) < hp := by omega
  obtain ⟨_, _, hp0, hR_isB, _, _, hp1, ⟨_, _, hblob_ver⟩, _, _, hp2, ⟨_, _, hblob_loc⟩, _, _, hp3, hR_rem,
    _, _, hp4, ⟨_, _, hblob_rk⟩, _, _, hp5, ⟨_, _, hblob_prev⟩, _, _, hp6, hR_pend, _, _, hp7, ⟨hm_ep, hf_ep⟩,
    _, _, hp8, hR_cEps, _, _, hp9, hR_sc, _, _, hp10, hR_rcs, ⟨_, _, hblob_pq⟩⟩ := hRepr
  have hsp_all : ∀ j ≤ 10, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp := fun j hj => by
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> (dsimp [spinePtr]; omega)
  have hR_rem0 : Repr w (@sEnc (atomicSig 0 Empty) _) hb_base hp m0 (.opt (.base .idKey)) remId? (m0 (spinePtr m0 (m0 (fp + (dst + 1))) 3)) := by
    cases remId? <;> exact hR_rem
  let p1 : List Bool := [isB]; let p2 := p1 ++ BitCodec.encode ver; let p3 := p2 ++ BitCodec.encode locId
  let p4 := p3 ++ BitCodec.encode remId?; let p5 := p4 ++ BitCodec.encode rk; let p6 := p5 ++ BitCodec.encode prevCtr
  let p7 := p6 ++ encOptSenderChain sc?; let p8 := p7 ++ (((rcs.take 5).flatMap fun rc => true :: encRecvChainVal rc) ++ [false])
  let p9 := p8 ++ [pend]; let p10 := p9 ++ BitCodec.encode pqSt; let p11 := p10 ++ BitCodec.encode ep
  let p12 := p11 ++ ((cEps.flatMap fun e => true :: BitCodec.encode e) ++ [false])
  have hp12_eq : p12 = bs_target := by simp only [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, bs_target, henc_parts, List.append_assoc]
  have hp12_len : p12.length = L := by rw [hp12_eq]
  have hlen_le : ∀ {a b : List Bool}, (a ++ b).length ≤ L → a.length ≤ L := fun h => by rw [List.length_append] at h; omega
  have hl11 : p11.length ≤ L := hlen_le hp12_len.le; have hl10 : p10.length ≤ L := hlen_le hl11
  have hl9 : p9.length ≤ L := hlen_le hl10; have hl8 : p8.length ≤ L := hlen_le hl9
  have hl7 : p7.length ≤ L := hlen_le hl8; have hl6 : p6.length ≤ L := hlen_le hl7
  have hl5 : p5.length ≤ L := hlen_le hl6; have hl4 : p4.length ≤ L := hlen_le hl5
  have hl3 : p3.length ≤ L := hlen_le hl4; have hl2 : p2.length ≤ L := hlen_le hl3; have hl1 : p1.length ≤ L := hlen_le hl2
  have hver : (BitCodec.encode ver).length = 32 := encode_bv_length ver
  have hloc : (BitCodec.encode locId).length = 256 := encode_identityKey_len locId
  have hrk : (BitCodec.encode rk).length = 256 := encode_bv_length rk
  have hprev : (BitCodec.encode prevCtr).length = 32 := encode_bv_length prevCtr
  have hS0 := appendSetup_det (spec := spec) (M := M) oF hb1 fp hp m0 q0 hw (fits_mono hSF.2 (by omega))
  obtain ⟨_, hg1⟩ := emitSpineBool_det (spec := spec) (M := M) (oF + 13) dst 0 hb2 fp hp L m0 q0 [] isB hw hslot (fun j hj => hsp_all j (by omega)) hR_isB hSF (by simpa [p1] using hl1)
  obtain ⟨_, hg2⟩ := emitSpineBlob_det (spec := spec) (M := M) (oF + 34) dst 1 5 hb3 fp hp hb_base L 4 _ m0 q0 p1 (BitCodec.encode ver) hw hslot (fun j hj => hsp_all j (by omega)) rfl (by omega) (by decide) hver hblob_ver hSF (by simp only [p2, List.length_append, hver] at hl2; omega)
  obtain ⟨_, hg3⟩ := emitSpineBlob_det (spec := spec) (M := M) (oF + 88) dst 2 8 hb4 fp hp hb_base L 32 _ m0 q0 p2 (BitCodec.encode locId) hw hslot (fun j hj => hsp_all j (by omega)) rfl le_rfl (by decide) hloc hblob_loc hSF (by simp only [p3, List.length_append, hloc] at hl3; omega)
  obtain ⟨_, hg4⟩ := emitRemId_det (spec := spec) (M := M) (oF + 144) dst hb5 fp hp hb_base L m0 q0 p3 remId? hw hslot (fun j hj => hsp_all j (by omega)) hR_rem0 hSF (by simpa [p4] using hl4)
  obtain ⟨_, hg5⟩ := emitSpineBlob_det (spec := spec) (M := M) (oF + 241) dst 4 8 hb6 fp hp hb_base L 32 _ m0 q0 p4 (BitCodec.encode rk) hw hslot (fun j hj => hsp_all j (by omega)) rfl le_rfl (by decide) hrk hblob_rk hSF (by simp only [p5, List.length_append, hrk] at hl5; omega)
  obtain ⟨_, hg6⟩ := emitSpineBlob_det (spec := spec) (M := M) (oF + 301) dst 5 5 hb7 fp hp hb_base L 4 _ m0 q0 p5 (BitCodec.encode prevCtr) hw hslot (fun j hj => hsp_all j (by omega)) rfl (by omega) (by decide) hprev hblob_prev hSF (by simp only [p6, List.length_append, hprev] at hl6; omega)
  obtain ⟨_, hg7⟩ := emitSc_det (spec := spec) (M := M) (oF + 363) dst hb8 fp hp hb_base L m0 q0 p6 sc? hw hslot (fun j hj => hsp_all j (by omega)) hR_sc hSF (by simpa [p7] using hl7)
  obtain ⟨_, hg8⟩ := emitRecvChains_det (spec := spec) (M := M) (oF + 632) dst hb9 fp hp hb_base L m0 q0 p7 rcs hw hslot hsp_all hR_rcs hSF (by simpa [p8, List.length_append] using hl8)
  obtain ⟨_, hg9⟩ := emitSpineBool_det (spec := spec) (M := M) (oF + 1100) dst 6 hb10 fp hp L m0 q0 p8 pend hw hslot (fun j hj => hsp_all j (by omega)) hR_pend hSF (by simpa [p9, List.length_append] using hl9)
  obtain ⟨_, hg10⟩ := emitPqSt_det (spec := spec) (M := M) (oF + 1133) dst hb11 fp hp hb_base L m0 q0 p9 pqSt hw hslot hsp_all hblob_pq hSF (by simpa [p10] using hl10)
  obtain ⟨_, hg11⟩ := emitEp_det (spec := spec) (M := M) (oF + 1219) dst hb12 fp hp L ep m0 q0 p10 hw hslot (fun j hj => hsp_all j (by omega)) hm_ep hf_ep hSF (by simpa [p11] using hl11)
  obtain ⟨_, hg12⟩ := emitCEps_det (spec := spec) (M := M) (oF + 1320) dst hb13 fp hp hb_base L m0 q0 p11 cEps hw hslot (fun j hj => hsp_all j (by omega)) hR_cEps hSF (by simpa [p12, List.length_append] using hp12_len.le)
  have hFin := appendFin_det (spec := spec) (M := M) (oF + 1478) dst hb14 fp hp hb_base m0 q0 bs_target hw hL_pos hSF.1
    (fits_mono hSF.2 (by omega)) hbh (by omega)
    (fits_mono hSF.2 (by have hdiv : (L - 1) / w ≤ L := le_trans (Nat.div_le_self _ _) (by omega); generalize (L - 1) / w = q at hdiv ⊢; omega))
  have c01 := det_chain hS0 (hg1.mono' (Q' := fun _ c' => AppendSt w fp hp m0 q0 p1 c') (fun _ h => h) (fun _ _ _ h => by simpa [p1] using h) le_rfl) (ltot := 34)
  have c06 := det_chain (det_chain (det_chain (det_chain (det_chain c01 hg2 (ltot := 88)) hg3 (ltot := 144)) hg4 (ltot := 241)) hg5 (ltot := 301)) hg6 (ltot := 363)
  have c12 := det_chain (det_chain (det_chain (det_chain (det_chain (det_chain c06 hg7 (ltot := 632)) hg8 (ltot := 1100)) hg9 (ltot := 1133)) hg10 (ltot := 1219)) hg11 (ltot := 1320)) hg12 (ltot := 1478)
  have cAll := det_chain_le c12 (det_pre (P' := AppendSt w fp hp m0 q0 p12) hFin (fun _ h => hp12_eq ▸ h))
    (ltot := 1490) (ttot := ghostJoinExtra (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))))
    (ht := by unfold ghostJoinExtra; dsimp only [drRecvChainT, ReductionDsl.PK, ReductionDsl.BV256, ReductionDsl.U32, Ty.denote, AtomicSort.den]; omega)
  refine ⟨_, cAll.mono' (fun _ h => h.2) (fun _ _ ⟨_, hq0', hfp', hhp', hm0'⟩ ⟨hqF, hFpF, hHpF, hmemF, hpos4, hfLF, hblobF, hdstF⟩ _ => ?_) le_rfl⟩
  have hwf_le : wordsFor w L ≤ L := wordsFor_le_self (w := w) (L := L) (by omega)
  refine ⟨by rw [hqF, hq0'], by rw [hFpF, hfp'], by rw [hhp', hHpF]; omega, by rw [hhp', hHpF]; unfold L at hwf_le; omega,
    fun a ha hne => by rw [hhp'] at ha; rw [hfp'] at hne; rw [hmemF a ha hne, hm0'], by rw [hfp', hdstF]; exact ⟨hpos4, hfLF, hblobF⟩⟩

end JoinFin

/-! ## 9. Modular `SmallP` (`wideSum N = 0`), `GenOK`, and `atomicGhostStateTbl` -/

section JoinWide

private theorem sp_nav {N dst k : Nat} (hN : 15 ≤ N) (hd : dst + 1 ≤ N) : SmallP N (navSpineCode dst k) := by
  have hh : ∀ m, SmallP N (navHops m) := fun m => by
    induction m with | zero => trivial | succ m ih => rw [navHops, smallP_append]; exact ⟨ih, smallP_le15 _ hN⟩
  rw [navSpineCode, smallP_append]; exact ⟨⟨by simp [SmallF]; omega, by simp [SmallF]; omega, trivial, trivial, trivial⟩, hh k⟩

private theorem sp_raw {N shift o : Nat} (hN : 15 ≤ N) (hs : shift ≤ 8) (ho : o + 47 ≤ N) : SmallP N (emitRawBlobCode shift o) := by
  rw [emitRawBlobCode, smallP_append]
  exact ⟨⟨by simp [SmallF]; omega, trivial, by simp [SmallF], by simp [SmallF]; omega, trivial, trivial⟩,
    smallP_while (by omega) (smallP_le15 rawBodyCode hN) (by omega)⟩

private theorem sp_framed {N o : Nat} (hN : 15 ≤ N) (ho : o + 66 ≤ N) : SmallP N (emitFramedBv256Code o) := by
  simp only [emitFramedBv256Code, smallP_append]
  exact ⟨⟨smallP_le15 _ hN, smallP_while (by omega) (smallP_le15 convBodyCode hN) (by omega)⟩, smallP_le15 emitFalseCode hN⟩

private theorem sp_bytes {N o : Nat} (hN : 15 ≤ N) (ho : o + 60 ≤ N) : SmallP N (emitBytesCode o) := by
  simp only [emitBytesCode, smallP_append]
  exact ⟨⟨smallP_le15 _ hN, smallP_while (by omega) (smallP_le15 bodyCode hN) (by omega)⟩, smallP_le15 emitFalseCode hN⟩

private theorem sp_nat {N o : Nat} (hN : 15 ≤ N) (ho : o + 82 ≤ N) : SmallP N (emitNatCode o) := by
  simp only [emitNatCode, smallP_append]
  exact ⟨⟨⟨⟨smallP_le15 natSetupCode hN, smallP_while (by omega) (smallP_le15 nat4BodyCode hN) (by omega)⟩,
    smallP_le15 _ hN⟩, smallP_while (by omega) (smallP_le15 nat1BodyCode hN) (by omega)⟩, smallP_le15 emitZero2Code hN⟩

private theorem sp_ghostStateJoinFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst + 2 ≤ N)
    (ho : oF + 1490 ≤ N) : SmallP N (ghostStateJoinFin w dst oF) := by
  have hd1 : dst + 1 ≤ N := by omega
  have hBool : ∀ k, SmallP N (emitSpineBoolCode dst k) := fun k => by
    simp only [emitSpineBoolCode, smallP_append]; exact ⟨⟨sp_nav hN hd1, smallP_le15 _ hN⟩, smallP_le15 _ hN⟩
  have hBlob : ∀ k shift o, shift ≤ 8 → o + (52 + 2 * k) ≤ N → SmallP N (emitSpineBlobCode dst k shift o) := fun k shift o hs ho' => by
    simp only [emitSpineBlobCode, smallP_append]; exact ⟨⟨sp_nav hN hd1, smallP_le15 _ hN⟩, sp_raw hN hs (by omega)⟩
  have hRem : SmallP N (emitRemIdCode dst (oF + 144)) := by
    rw [emitRemIdCode, smallP_append, smallP_append]
    exact ⟨⟨sp_nav hN hd1, smallP_le15 _ hN⟩, smallP_ite (by omega)
      (by simp only [remIdSomeCode, smallP_append]; exact ⟨⟨⟨smallP_le15 _ hN, smallP_le15 emitTrueCode hN⟩, smallP_le15 _ hN⟩, sp_raw hN le_rfl (by omega)⟩)
      (by omega) (smallP_le15 emitFalseCode hN)⟩
  have hSc : SmallP N (emitScCode dst (oF + 363)) := by
    rw [emitScCode, smallP_append, smallP_append]
    exact ⟨⟨sp_nav hN hd1, smallP_le15 _ hN⟩, smallP_ite (by omega)
      (by simp only [scSomeCode, smallP_append]; exact ⟨⟨⟨⟨⟨smallP_le15 _ hN, smallP_le15 emitTrueCode hN⟩,
        ⟨smallP_le15 scPubNav hN, sp_raw hN le_rfl (by omega)⟩⟩, ⟨smallP_le15 scPrivNav hN, sp_raw hN le_rfl (by omega)⟩⟩,
        ⟨smallP_le15 scCkNav hN, sp_raw hN le_rfl (by omega)⟩⟩, ⟨smallP_le15 scIdxNav hN, sp_raw hN (by omega) (by omega)⟩⟩)
      (by omega) (smallP_le15 emitFalseCode hN)⟩
  have hRcs : SmallP N (emitRecvChainsCode dst (oF + 632)) := by
    rw [emitRecvChainsCode, smallP_append, smallP_append, rcSetup, smallP_append]
    refine ⟨⟨⟨sp_nav hN hd1, smallP_le15 rcInitCode hN⟩, smallP_while (by omega) ?_ (by omega)⟩, smallP_le15 emitFalseCode hN⟩
    rw [rcBody, smallP_append, smallP_append, smallP_append, smallP_append, smallP_append, smallP_append]
    refine ⟨⟨⟨⟨⟨⟨smallP_le15 emitTrueCode hN, smallP_le15 rcHeadNav hN⟩, sp_raw hN le_rfl (by omega)⟩, smallP_le15 ckLoadCode hN⟩,
      smallP_ite (by omega) (by simp only [ckSomeCode, smallP_append]; exact ⟨⟨⟨smallP_le15 ckSavePair hN, smallP_le15 emitTrueCode hN⟩,
        ⟨smallP_le15 ckKeyNav hN, sp_raw hN le_rfl (by omega)⟩⟩, ⟨smallP_le15 ckIdxNav hN, sp_raw hN (by omega) (by omega)⟩⟩) (by omega) (smallP_le15 emitFalseCode hN)⟩,
      by rw [mkSectionCode, smallP_append, smallP_append]; exact ⟨⟨smallP_le15 mkSetup hN, smallP_while (by omega) (by
        simp only [mkBody, smallP_append]; exact ⟨⟨⟨⟨⟨smallP_le15 emitTrueCode hN, smallP_le15 mkSeedNav hN⟩,
          sp_framed hN (by omega)⟩, smallP_le15 mkCtrNav hN⟩, sp_raw hN (by omega) (by omega)⟩, smallP_le15 mkDec hN⟩) (by omega)⟩,
        smallP_le15 emitFalseCode hN⟩⟩, smallP_le15 cEpsDec hN⟩
  have hCEps : SmallP N (emitCEpsCode dst (oF + 1320)) := by
    rw [emitCEpsCode, smallP_append, smallP_append, cEpsSetup, smallP_append]
    exact ⟨⟨⟨sp_nav hN hd1, smallP_le15 cEpsInitCode hN⟩, smallP_while (by omega) (by
      simp only [cEpsBody, smallP_append]; exact ⟨⟨⟨smallP_le15 emitTrueCode hN, smallP_le15 cEpsLoadCell hN⟩,
        sp_nat hN (by omega)⟩, smallP_le15 cEpsDec hN⟩) (by omega)⟩, smallP_le15 emitFalseCode hN⟩
  simp only [ghostStateJoinFin, smallP_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by simp only [appendSetupCode, SmallP, SmallF, true_and, and_true]; omega,
    hBool 0⟩, hBlob 1 5 _ (by omega) (by omega)⟩, hBlob 2 8 _ le_rfl (by omega)⟩, hRem⟩,
    hBlob 4 8 _ le_rfl (by omega)⟩, hBlob 5 5 _ (by omega) (by omega)⟩, hSc⟩, hRcs⟩, hBool 6⟩,
    by rw [emitPqStCode, smallP_append]; exact ⟨sp_nav hN hd1, sp_bytes hN (by omega)⟩⟩,
    by simp only [emitEpCode, smallP_append]; exact ⟨⟨sp_nav hN hd1, smallP_le15 _ hN⟩, sp_nat hN (by omega)⟩⟩,
    hCEps⟩, by simp only [appendFinCode, SmallP, SmallF, true_and, and_true]; omega⟩

private theorem finW_ghostStateJoin {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => ghostStateJoinFin w dst oF) 1490 2 0 := fun _ dst oF hd ho =>
  ⟨ghostStateJoinFin_length w dst oF, (wideSum_of_smallP hN (sp_ghostStateJoinFin hN hwN hd ho)).le⟩

end JoinWide

section Table

variable (ℓ : Nat) (Pt : Type)

@[expose] def codeGhostStateJoin (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => ghostStateJoinFin w dst oF)

theorem genW_ghostStateJoin {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeGhostStateJoin w ga la) (la + 1490) (opReq ra) (La + 0) :=
  genW_un hA (finW_ghostStateJoin hN hwN) le_rfl

theorem gen_ghostStateJoin [BitCodec Pt] {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.ghostStateJoin))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeGhostStateJoin w ga la) (la + 1490) (opReq ra)
      (fun ρ => Xa ρ + ghostJoinExtra (a.eval ρ))
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.ghostStateJoin a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeGhostStateJoin, codeUn, List.length_append, hlA, ghostStateJoinFin_length],
    fun ρ => tA ρ + ghostJoinExtra (a.eval ρ), fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeGhostStateJoin, codeUn] at hblk
  have hblkF : BlockAt p (oP + la) (ghostStateJoinFin w dst (oP + la)) :=
    @Eq.subst Nat (fun k => BlockAt p (oP + k) (ghostStateJoinFin w dst (oP + la))) _ _ (hlA offs (dst + 1) oP) hblk.right
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.ghostStateJoin a) a
    offs dst room oP la 1490 tA (fun ρ => ghostJoinExtra (a.eval ρ))
    (by omega) (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1)
    fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := ghostStateJoinFin_det (spec := spec) (w := w) (M := M) (p := p)
    ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by omega) (by omega) hblkF
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ => ⟨⟨hb0, hw', hbh, hfit⟩, hR⟩) (fun _ _ _ h => h) le_rfl⟩

@[expose] def ghostStateJoinOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .ghostStateJoin where
  code := codeGhostStateJoin w; len := fun la => la + 1490; req := opReq; x := ghostJoinExtra

@[expose] def atomicGhostStateTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .ghostStateJoin => some (ghostStateJoinOp ℓ Pt w)
  | _ => none

theorem atomicGhostStateTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicGhostStateTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h; cases o <;> simp only [atomicGhostStateTbl, reduceCtorEq, Option.some.injEq] at h
  case ghostStateJoin => subst h; intro M Γ a ga la ra Xa hA; exact gen_ghostStateJoin ℓ Pt hw a ga la ra Xa hA

end Table

end Computational.Proofs.WordRAM.Compile.InlineGhostState
