/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineGhostState  -- proof-setup: allow-public-import

/-!
# Inline `GhostState` split entry (`ghostStateSplit`, lane L1e)

Untrusted. Macro-free inline compilation of `.ghostStateSplit` (`GhostStT → ghostPartsT`,
`cost = 16`, `64 ≤ w`), parsing a flat `BitCodec.encode g` bit-stream blob directly into the
12-component `ghostPartsT` heap representation.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords natToBits bitsToNat instBitCodecList)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits
  PK IdKey BV256 U32 B drSenderChainT drRecvChainT ghostPartsT GhostStT partyToBool
  ghostSplitEval ghostStIo)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.HKDF (bytesToKey32)
open _root_.CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState)
open Computational.Proofs.WordRAM.RamLib.Run (InR)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt cellPtr
  ValFitsW triePathBelow)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries AgreeOn Repr_mono Repr_stable Repr_transfer unpackWords_congr)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_loop det_vac
  det_ite_true det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one
  and_two_pow_sub_one_lt shift_one_lt shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb
  unpackWords_eq_iff_sb memW memW_other sb_memW_lt sb_memW_field memW_inv)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3
  u4 u5 rdCode wrCode rd_det wr_det Keep copyLoop CopyInv copyLoop_det bodyCode stepCode
  det_paramG fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem
  encode_bv_length wordsFor_le_self div_lt_wordsFor div_le_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_cons fl_append fl_length
  encode_eq_fl wordsFor_eq)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dB deframe deframe_length
  encode_bytes_dB dfixCode dstepCode dbodyCode deconvLoop dfix_det dstep_det and_one_of_testBit)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (foldr_pack_getLsbD encode_bv_deframe
  flatMap_encode_deframe)
open Computational.Proofs.WordRAM.DslBitCodecProofs (natToBits_length_le encode_nat_length
  encode_nat_length_le)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap spread4
  spread4_lt spread4_list natBody encode_nat_eq_natBody natBody_zero natToBits_pos natBody_step1
  encode_publicKey_len encode_identityKey_len det_loop_var loopTimeVar loopTimeVar_const loopGVar
  det_vac_of blockAt_while_parts blockAt_ite_parts det_chain det_chain_le det_pre det_reassoc
  progPreserves progNoStore execs_preserves execs_noStore smallP_le15 smallP_while smallP_ite
  take_succ_flatMap_g take_flatMap_length_le_g loopTimeVar_list_g
  emitFieldCode emitField_det emitFalseCode mask8Code stepS8Code rawBodyCode cellPtr_succ_right)

local syntax "gsimp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| gsimp [$ls,*]) =>
    `(tactic| simp +decide only [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
      Function.update_apply, ite_true, ite_false, $ls,*])

local syntax "gsafe" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| gsafe [$ls,*]) =>
    `(tactic| simp +decide only [SafeAll, Safe, execs_cons, execs_nil, exec, RAMBinOp.eval,
      set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and, and_true, $ls,*])

local macro "upd_ne" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by omega)]))

/-! ## 1. Pure `BitCodec` & `ghostSplitEval` identities, `unspread4`, and budget -/

section SplitPure

private theorem getElem_idx_eq {α : Type} (l : List α) {i j : Nat} (heq : i = j)
    (hi : i < l.length) : l[i]'hi = l[j]'(heq ▸ hi) := by cases heq; rfl

theorem encode_party_eq (p : Party) : BitCodec.encode p = [partyToBool p] := by cases p <;> rfl

/-- `BitCodec.encode (HKDF.bytesToKey32 bs)` equals `deframe 32 bs` for every `bs`. -/
theorem encode_bytesToKey32_eq_deframe (bs : List (BitVec 8)) :
    BitCodec.encode (bytesToKey32 bs) = deframe 32 bs :=
  encode_bv_deframe 32 rfl (bytesToKey32 bs) bs (foldr_pack_getLsbD 256 bs)

/-- `BitCodec.encode (HKDF.bytesToKey32 priv.bytes.toList)` equals `BitCodec.encode priv`. -/
theorem encode_privateKey_eq_bytesToKey32 (priv : PrivateKey) :
    BitCodec.encode (bytesToKey32 priv.bytes.toList) = BitCodec.encode priv := by
  rw [encode_bytesToKey32_eq_deframe]
  change deframe 32 priv.bytes.toList = priv.bytes.toList.flatMap BitCodec.encode
  rw [flatMap_encode_deframe]; simp

/-- Exact 12-piece sequential decomposition of `BitCodec.encode g`. -/
theorem encode_ghostState_eq (g : GhostState (List (BitVec 8))) :
    let st := g.session
    BitCodec.encode g =
      [partyToBool g.party] ++
      BitCodec.encode st.sessionVersion ++
      BitCodec.encode st.localIdentity ++
      BitCodec.encode st.remoteIdentity ++
      BitCodec.encode st.rootKey ++
      BitCodec.encode st.previousCounter ++
      BitCodec.encode st.senderChain ++
      (((st.receiverChains.take 5).flatMap fun rc => true :: BitCodec.encode rc) ++
        ((st.receiverChains.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++ [false]) ++
      [st.pendingPreKey] ++
      BitCodec.encode st.pqRatchetState ++
      BitCodec.encode g.epoch ++
      ((g.chainEpochs.flatMap fun e => true :: BitCodec.encode e) ++ [false]) := by
  change BitCodec.encode g.party ++
    ((BitCodec.encode g.session.sessionVersion ++
      (BitCodec.encode g.session.localIdentity ++
        (BitCodec.encode g.session.remoteIdentity ++
          (BitCodec.encode g.session.rootKey ++
            (BitCodec.encode g.session.previousCounter ++
              (BitCodec.encode g.session.senderChain ++
                (BitCodec.encode g.session.receiverChains ++
                  ([g.session.pendingPreKey] ++ BitCodec.encode g.session.pqRatchetState)))))))) ++
     (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs)) = _
  have hrc : BitCodec.encode g.session.receiverChains =
      ((g.session.receiverChains.take 5).flatMap fun rc => true :: BitCodec.encode rc) ++
        ((g.session.receiverChains.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++
        [false] := by
    rw [encodeList_eq_flatMap g.session.receiverChains]
    conv_lhs => rw [← List.take_append_drop 5 g.session.receiverChains, List.flatMap_append]
  rw [encode_party_eq, hrc, encodeList_eq_flatMap g.chainEpochs]
  simp only [List.append_assoc]

/-- Inverse of `spread4`: extracts bits `1, 3, 5, 7` of `g` into a 4-bit nibble `0 .. 15`. -/
@[expose] def unspread4 (g : Nat) : Nat :=
  let u := (g >>> 1) &&& 85
  let v := (u ||| (u >>> 1)) &&& 51
  (v ||| (v >>> 2)) &&& 15

private theorem spread4_and_85_fin (x : Fin 16) : spread4 x.val &&& 85 = 85 := by revert x; decide
private theorem unspread4_spread4_fin (x : Fin 16) : unspread4 (spread4 x.val) = x.val := by revert x; decide
private theorem spread4_and_85 {x : Nat} (hx : x < 16) : spread4 x &&& 85 = 85 := spread4_and_85_fin ⟨x, hx⟩
private theorem unspread4_spread4 {x : Nat} (hx : x < 16) : unspread4 (spread4 x) = x := unspread4_spread4_fin ⟨x, hx⟩

private theorem unspread4_mod256 (g : Nat) : unspread4 g = unspread4 (g % 256) := by
  have heq : (g >>> 1) &&& 85 = ((g % 256) >>> 1) &&& 85 := by
    apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_shiftRight]
    rcases Nat.lt_or_ge i 7 with hi | hi
    · rw [show (256 : Nat) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow]; simp [show 1 + i < 8 by omega]
    · have h85 : (85 : Nat).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hi))
      simp [h85]
  unfold unspread4; rw [heq]

private theorem and_85_mod256 (g : Nat) : g &&& 85 = (g % 256) &&& 85 := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
  rcases Nat.lt_or_ge i 8 with hi | hi
  · rw [show (256 : Nat) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow]; simp [hi]
  · have h85 : (85 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hi))
    simp [h85]

private theorem mod256_eq_of_testBit {g y : Nat} (hy : y < 256)
    (h : ∀ t, t < 8 → g.testBit t = y.testBit t) : g % 256 = y := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (256 : Nat) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow]
  by_cases hi : i < 8
  · simp [hi, h i hi]
  · have hy' : y.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show y < 2 ^ 8 by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hi, hy']

private theorem ge8_of_natToBits_len_ge4 {n : Nat} (h : 4 ≤ (natToBits n).length) : 8 ≤ n := by
  by_contra hlt
  have : (natToBits n).length ≤ 3 := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [natToBits]
  omega

private theorem natBody_step4_ge8 {n : Nat} (hn : 8 ≤ n) :
    natBody n = List.ofFn (fun t : Fin 8 => (spread4 (n % 16)).testBit t.val) ++ natBody (n / 16) := by
  have hb (k : Nat) (hk : k < 4) : (n / 2 ^ k).testBit 0 = (n % 16).testBit k := by
    rw [show n / 2 ^ k = n >>> k by simp [Nat.shiftRight_eq_div_pow], Nat.testBit_shiftRight,
      show (16 : Nat) = 2 ^ 4 by norm_num, Nat.testBit_mod_two_pow]; simp [hk]
  rw [natBody_step1 (by omega), natBody_step1 (by omega), show n / 2 / 2 = n / 4 by omega,
    natBody_step1 (by omega), show n / 4 / 2 = n / 8 by omega,
    natBody_step1 (by omega), show n / 8 / 2 = n / 16 by omega]
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one, show (2 : Nat) ^ 2 = 4 from rfl,
    show (2 : Nat) ^ 3 = 8 from rfl] at b0 b1 b2 b3
  rw [b0, b1, b2, b3, spread4_list (Nat.mod_lt n (by omega))]; rfl

private theorem natToBits_length_div_pow2 :
    ∀ (j n : Nat), (natToBits (n / 2 ^ j)).length = (natToBits n).length - j
  | 0, n => by simp
  | j + 1, n => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [natToBits]
    · rw [natToBits_pos hpos, List.length_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        natToBits_length_div_pow2 j (n / 2)]; omega

private theorem natBody_drop :
    ∀ (j n : Nat), (natBody n).drop (2 * j) = natBody (n / 2 ^ j)
  | 0, n => by simp
  | j + 1, n => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [natBody_zero]
    · rw [natBody_step1 hpos, show 2 * (j + 1) = 2 + 2 * j by omega, ← List.drop_drop]
      simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact natBody_drop j (n / 2)

private theorem natToBits_lt_pow (n : Nat) : n < 2 ^ (natToBits n).length :=
  Nat.div_eq_zero_iff.mp (InlineGhostState.div_pow2_zero n) |>.resolve_left (by positivity)

private theorem natToBits_len_le_of_fits {w n : Nat} (hf : Fits w n) : (natToBits n).length ≤ w := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [natToBits]
  · have h1 := natToBits_length_le n; unfold bits at h1
    have := Nat.log_lt_of_lt_pow (by omega) hf; omega

/-- Extra time bound of `ghostStateSplitFin`. -/
@[expose] def ghostSplitExtra (g : GhostState (List (BitVec 8))) : Nat :=
  let st := g.session
  12000 +
    ((st.receiverChains.take 5).map fun rc =>
      3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum).sum +
    ((st.receiverChains.drop 5).map fun rc =>
      200 + (rc.messageKeys.map fun mk => 100 + 26 * mk.seed.length).sum).sum +
    70 * st.pqRatchetState.length +
    10 * bits g.epoch +
    (g.chainEpochs.map fun e => 39 * (bits e / 4) + 210).sum

private theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Nat) (c : Nat)
    (h : ∀ x, f x ≤ c * g x) : (l.map f).sum ≤ c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add]; exact Nat.add_le_add (h x) ih

private theorem ghostSplitExtra_le_budget {ℓ : Nat} {Pt : Type} (g : GhostState (List (BitVec 8))) :
    ghostSplitExtra g ≤
      1377 * (atomicPureOps ℓ Pt).cost .ghostStateSplit +
        1377 * (atomicPureOps ℓ Pt).ioW .ghostStateSplit g := by
  have hioW :
      ghostStIo g + ((g.session.pqRatchetState.length + 31) / 32 + 1) +
        (bits g.epoch / 256 + 1) + (g.chainEpochs.map fun e => bits e / 256 + 1).sum ≤
      (atomicPureOps ℓ Pt).ioW .ghostStateSplit g := by
    change _ ≤ ghostStIo g + (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io (ghostSplitEval g)
    unfold ghostSplitEval; simp only [Ty.io, AtomicSort.io]; dsimp only [Ty.denote]; omega
  have hmk1 (mks : List MessageKeyGenerator) := list_sum_map_le mks
    (fun mk => 1800 + 26 * mk.seed.length) (fun mk => (mk.seed.length + 31) / 32 + 2) 1377 (fun _ => by omega)
  have hmk2 (mks : List MessageKeyGenerator) := list_sum_map_le mks
    (fun mk => 100 + 26 * mk.seed.length) (fun mk => (mk.seed.length + 31) / 32 + 2) 1377 (fun _ => by omega)
  have hrc1 := list_sum_map_le (g.session.receiverChains.take 5)
    (fun rc => 3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum)
    (fun rc => 8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum) 1377
    (fun rc => by have := hmk1 rc.messageKeys; omega)
  have hrc2 := list_sum_map_le (g.session.receiverChains.drop 5)
    (fun rc => 200 + (rc.messageKeys.map fun mk => 100 + 26 * mk.seed.length).sum)
    (fun rc => 8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum) 1377
    (fun rc => by have := hmk2 rc.messageKeys; omega)
  have hrc : ((g.session.receiverChains.take 5).map fun rc =>
        3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum).sum +
      ((g.session.receiverChains.drop 5).map fun rc =>
        200 + (rc.messageKeys.map fun mk => 100 + 26 * mk.seed.length).sum).sum ≤
      1377 * (g.session.receiverChains.map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum := by
    conv_rhs => rw [← List.take_append_drop 5 g.session.receiverChains, List.map_append, List.sum_append]
    omega
  have hce := list_sum_map_le g.chainEpochs (fun e => 39 * (bits e / 4) + 210)
    (fun e => bits e / 256 + 1) 2754 (fun _ => by omega)
  unfold ghostStIo at hioW; unfold ghostSplitExtra; dsimp only; change _ ≤ 1377 * 16 + _; omega

end SplitPure

/-! ## 2. `Repr_mono_hb` & generic forward tail-linked list builder (`TailListInv`) -/

section TailList

private theorem triePathBelow_mono_hb (mem : Nat → Nat) {hb hb' hp : Nat} (h : hb ≤ hb') :
    ∀ d p i, triePathBelow mem hb' hp d p i → triePathBelow mem hb hp d p i
  | 0, _, _, hbp => fun hp0 => by have := hbp hp0; omega
  | d + 1, _, i, hbp => fun hp0 => by
    obtain ⟨h0, h1, h2⟩ := hbp hp0; exact ⟨by omega, h1, triePathBelow_mono_hb mem h d _ i h2⟩

/-- Widening the ghost heap lower bound `hb ≤ hb'` preserves `Repr`. -/
theorem Repr_mono_hb {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hb' hp : Nat} {mem : Nat → Nat} (h : hb ≤ hb') :
    ∀ (t : Ty S) (v : t.denote) (x : Nat),
      Repr w enc hb' hp mem t v x → Repr w enc hb hp mem t v x
  | .base _, _, _, ⟨h0, h1, hm1, hm2, hm3, hm4⟩ => ⟨h0, h1, hm1, by omega, hm3, hm4⟩
  | .unit, _, _, hr | .bool, _, _, hr | .nat, _, _, hr | .opt _, none, _, hr => hr
  | .opt t, some a, _, ⟨h0, h1, h2, h3⟩ => ⟨h0, by omega, h2, Repr_mono_hb h t a _ h3⟩
  | .prod t u, v, _, ⟨h0, h1, h2, h3, h4⟩ =>
      ⟨h0, by omega, h2, Repr_mono_hb h t v.1 _ h3, Repr_mono_hb h u v.2 _ h4⟩
  | .sum t _, .inl a, _, ⟨h0, h1, h2, h3, h4⟩ => ⟨h0, by omega, h2, h3, Repr_mono_hb h t a _ h4⟩
  | .sum _ u, .inr b, _, ⟨h0, h1, h2, h3, h4⟩ => ⟨h0, by omega, h2, h3, Repr_mono_hb h u b _ h4⟩
  | .list t, _, _, ⟨h0, h1, h2, h3, h4, h5⟩ =>
      ⟨h0, by omega, h2, h3, h4, fun k hk =>
        let ⟨h6, h7, h8⟩ := h5 k hk; ⟨by omega, h7, Repr_mono_hb h t _ _ h8⟩⟩
  | .tbl t, _, _, ⟨h0, h1, h2, h3⟩ =>
      ⟨h0, by omega, h2, fun i hi =>
        let ⟨h4, h5⟩ := h3 i hi; ⟨triePathBelow_mono_hb mem h w _ i h4, Repr_mono_hb h t _ _ h5⟩⟩

/-- Forward tail-linked list construction invariant at header `hdr` (`[hdr, hdr + 2)`). -/
structure TailListInv {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (t : Ty S) (hb_list hdr : Nat) (l_done : List t.denote) (e_los cells : List Nat)
    (tail_slot hp_cur : Nat) (mem : Nat → Nat) : Prop where
  hlen_c : cells.length = l_done.length
  hlen_e : e_los.length = l_done.length
  hhdr0 : 0 < hdr
  hhb : hb_list ≤ hdr
  hhdr : hdr + 2 ≤ hp_cur
  htail : tail_slot = (match cells.getLast? with | none => hdr + 1 | some c => c + 1)
  hord0 : ∀ h0 : 0 < l_done.length, hdr + 2 ≤ e_los[0]'(by omega)
  hord : ∀ i (hi : i < l_done.length),
    e_los[i]'(by omega) ≤ cells[i]'(by omega) ∧
    cells[i]'(by omega) + 2 ≤ hp_cur ∧
    (∀ hnext : i + 1 < l_done.length, cells[i]'(by omega) + 2 ≤ e_los[i + 1]'(by omega))
  hl0 : ∀ h0 : 0 < l_done.length, mem (hdr + 1) = cells[0]'(by omega)
  hlinks : ∀ i (hi : i + 1 < l_done.length),
    mem ((cells[i]'(by omega)) + 1) = cells[i + 1]'(by omega)
  helem : ∀ i (hi : i < l_done.length),
    Repr w enc (e_los[i]'(by omega)) (cells[i]'(by omega)) mem t l_done[i]
      (mem (cells[i]'(by omega)))

private theorem TailListInv.mono_elo {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {hb_list hdr : Nat} {l_done : List t.denote} {e_los cells : List Nat}
    {tail_slot hp_cur : Nat} {mem : Nat → Nat}
    (h : TailListInv w enc t hb_list hdr l_done e_los cells tail_slot hp_cur mem) :
    ∀ i (hi : i < l_done.length), hdr + 2 ≤ e_los[i]'(by rw [h.hlen_e]; exact hi) := by
  intro i hi; induction i with
  | zero => exact h.hord0 hi
  | succ i ih =>
    have := ih (by omega); have := (h.hord i (by omega)).1; have := (h.hord i (by omega)).2.2 hi; omega

theorem tailListInv_tail_lt {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {hb_list hdr : Nat} {l_done : List t.denote} {e_los cells : List Nat}
    {tail_slot hp_cur : Nat} {mem : Nat → Nat}
    (h : TailListInv w enc t hb_list hdr l_done e_los cells tail_slot hp_cur mem) :
    hdr + 1 ≤ tail_slot ∧ tail_slot < hp_cur := by
  have hmono := h.mono_elo
  obtain ⟨hc, he, _, _, hhdr, htail, _, hord, _, _, _⟩ := h
  cases hcl : cells.getLast? with
  | none => rw [hcl] at htail; dsimp only at htail; omega
  | some c =>
    rw [hcl] at htail; dsimp only at htail
    have hpos : 0 < cells.length := List.length_pos_of_ne_nil (List.getLast?_isSome.mp (by simp [hcl]))
    have heq_last : cells[l_done.length - 1]'(by omega) = c := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hcl
      rw [getElem_idx_eq cells (by omega : l_done.length - 1 = cells.length - 1)]
      exact Option.some.inj hcl
    have hlast := hord (l_done.length - 1) (by omega)
    have helo := hmono (l_done.length - 1) (by omega)
    rw [heq_last] at hlast; omega

theorem tailListInv_init {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (t : Ty S) {hb_list hdr : Nat} (mem : Nat → Nat) (hhdr0 : 0 < hdr) (hhb : hb_list ≤ hdr) :
    TailListInv w enc t hb_list hdr [] [] [] (hdr + 1) (hdr + 2) mem :=
  ⟨rfl, rfl, hhdr0, hhb, le_rfl, rfl,
   fun h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
   fun h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
   fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- Monotonicity of `TailListInv` under memory changes above `hp_cur` (during element allocation). -/
theorem tailListInv_transfer {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {hb_list hdr : Nat} {l_done : List t.denote} {e_los cells : List Nat}
    {tail_slot hp_cur hp1 : Nat} {m0 m1 : Nat → Nat}
    (h : TailListInv w enc t hb_list hdr l_done e_los cells tail_slot hp_cur m0)
    (hm : AgreeOn hb_list hp_cur m0 m1) (hhp : hp_cur ≤ hp1) :
    TailListInv w enc t hb_list hdr l_done e_los cells tail_slot hp1 m1 := by
  have hmono := h.mono_elo
  obtain ⟨hc, he, h0, hhb, hhdr, htail, hord0, hord, hl0, hlinks, helem⟩ := h
  refine ⟨hc, he, h0, hhb, by omega, htail, hord0,
    fun i hi => ⟨(hord i hi).1, by have := (hord i hi).2.1; omega, (hord i hi).2.2⟩,
    fun hp => by rw [hm (hdr + 1) (by omega) (by omega)]; exact hl0 hp,
    fun i hi => by
      have := (hord i (by omega)).2.1; have := hmono i (by omega); have := (hord i (by omega)).1
      rw [hm (cells[i]'(by omega) + 1) (by omega) (by omega)]; exact hlinks i hi,
    fun i hi => by
      have := (hord i hi).2.1; have := hmono i hi; have := (hord i hi).1
      rw [hm (cells[i]'(by omega)) (by omega) (by omega)]
      exact Repr_stable w enc (hm.mono (by omega) (by omega)) t l_done[i] _ (helem i hi)⟩

/-- Appending one constructed element `v` (in `[hp_cur, hp1)`) and cons cell at `hp1`. -/
theorem tailListInv_snoc {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {hb_list hdr : Nat} {l_done : List t.denote} {e_los cells : List Nat}
    {tail_slot hp_cur hp1 elem_w : Nat} {v : t.denote} {m1 m2 : Nat → Nat}
    (h : TailListInv w enc t hb_list hdr l_done e_los cells tail_slot hp_cur m1)
    (hhp : hp_cur ≤ hp1)
    (hv : Repr w enc hp_cur hp1 m1 t v elem_w)
    (hm2_cell0 : m2 hp1 = elem_w)
    (hm2_tail : m2 tail_slot = hp1)
    (hm2_other : ∀ x, hb_list ≤ x → x < hp1 → x ≠ tail_slot → m2 x = m1 x) :
    TailListInv w enc t hb_list hdr (l_done ++ [v]) (e_los ++ [hp_cur]) (cells ++ [hp1])
      (hp1 + 1) (hp1 + 2) m2 := by
  have htl := tailListInv_tail_lt h
  have hmono := h.mono_elo
  obtain ⟨hc, he, h0, hhb, hhdr, htail, hord0, hord, hl0, hlinks, helem⟩ := h
  have htail_val : (l_done.length = 0 ∧ tail_slot = hdr + 1) ∨
      (∃ hpos : 0 < l_done.length, tail_slot = cells[l_done.length - 1]'(by omega) + 1) := by
    rcases Nat.eq_zero_or_pos l_done.length with hz | hpos
    · have hnil : cells = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; exact Or.inl ⟨hz, htail⟩
    · refine Or.inr ⟨hpos, ?_⟩
      have hlast : cells.getLast? = some (cells[l_done.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        congr 1; exact getElem_idx_eq cells (by omega) _
      rw [hlast] at htail; exact htail
  have htail_gt_cell : ∀ i (hi : i < l_done.length), cells[i]'(by omega) < tail_slot := by
    intro i hi; rcases htail_val with ⟨hz, _⟩ | ⟨_, hts⟩
    · omega
    · rw [hts]
      have hle_d : ∀ d (hd : i + d < l_done.length), cells[i]'(by omega) ≤ cells[i + d]'(by omega) := by
        intro d hd; induction d with
        | zero => simp
        | succ d ih =>
          have := ih (by omega); have := (hord (i + d) (by omega)).2.2 (by omega)
          have := (hord (i + d + 1) (by omega)).1
          rw [getElem_idx_eq cells (by omega : i + (d + 1) = i + d + 1)]; omega
      have := hle_d (l_done.length - 1 - i) (by omega)
      rw [getElem_idx_eq cells (by omega : l_done.length - 1 = i + (l_done.length - 1 - i))]; omega
  refine ⟨by simp [hc], by simp [he], h0, hhb, by omega, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    rcases Nat.eq_zero_or_pos l_done.length with hz | hpos
    · simp [he, hz]; omega
    · rw [List.getElem_append_left (by omega)]; exact hord0 hpos
  · intro i hi; rw [List.length_append, List.length_singleton] at hi
    rcases (show i < l_done.length ∨ i = l_done.length by omega) with hlt | rfl
    · simp only [List.getElem_append_left (by omega : i < e_los.length),
        List.getElem_append_left (by omega : i < cells.length)]
      refine ⟨(hord i hlt).1, by have := (hord i hlt).2.1; omega, fun hnext => ?_⟩
      rw [List.length_append, List.length_singleton] at hnext
      rcases (show i + 1 < l_done.length ∨ i + 1 = l_done.length by omega) with hlt2 | heq2
      · simp only [List.getElem_append_left (by omega : i + 1 < e_los.length)]; exact (hord i hlt).2.2 hlt2
      · rw [List.getElem_append_right (by omega : e_los.length ≤ i + 1)]
        simp only [show i + 1 - e_los.length = 0 by omega, List.getElem_singleton]; exact (hord i hlt).2.1
    · rw [List.getElem_append_right (by omega : e_los.length ≤ l_done.length),
        List.getElem_append_right (by omega : cells.length ≤ l_done.length)]
      simp only [he, hc, Nat.sub_self, List.getElem_singleton]
      exact ⟨hhp, le_rfl, fun hnext => by rw [List.length_append, List.length_singleton] at hnext; omega⟩
  · intro _; rcases htail_val with ⟨hz, hts⟩ | ⟨hpos, _⟩
    · simp only [hc, hz, le_rfl, List.getElem_append_right, Nat.sub_self, List.getElem_singleton]
      rw [← hts, hm2_tail]
    · rw [List.getElem_append_left (by omega)]
      have := hmono 0 hpos; have := (hord 0 hpos).1; have := htail_gt_cell 0 hpos
      rw [hm2_other (hdr + 1) (by omega) (by omega) (by omega)]; exact hl0 hpos
  · intro i hi; rw [List.length_append, List.length_singleton] at hi
    rcases (show i + 1 < l_done.length ∨ i + 1 = l_done.length by omega) with hlt2 | heq2
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      have := (hord i (by omega)).2.2 hlt2; have := (hord (i + 1) hlt2).1
      have := htail_gt_cell (i + 1) hlt2; have := (hord i (by omega)).2.1
      have := hmono i (by omega); have := (hord i (by omega)).1
      rw [hm2_other (cells[i]'(by omega) + 1) (by omega) (by omega) (by omega)]; exact hlinks i hlt2
    · rw [List.getElem_append_left (by omega)]
      simp only [heq2, hc, le_rfl, List.getElem_append_right, Nat.sub_self, List.getElem_singleton]
      rcases htail_val with ⟨hz, _⟩ | ⟨_, hts⟩
      · omega
      · have hi_eq : i = l_done.length - 1 := by omega
        subst hi_eq; rw [← hts, hm2_tail]
  · intro i hi; rw [List.length_append, List.length_singleton] at hi
    rcases (show i < l_done.length ∨ i = l_done.length by omega) with hlt | rfl
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_left hlt]
      have := hmono i hlt; have := (hord i hlt).1; have := (hord i hlt).2.1; have := htail_gt_cell i hlt
      rw [hm2_other (cells[i]'(by omega)) (by omega) (by omega) (by omega)]
      exact Repr_stable w enc (fun x hx1 hx2 => hm2_other x (by omega) (by omega) (by omega))
        t l_done[i] _ (helem i hlt)
    · simp only [he, hc, le_rfl, List.getElem_append_right, Nat.sub_self, List.getElem_singleton]
      rw [hm2_cell0]
      exact Repr_stable w enc (fun x hx1 hx2 => hm2_other x (by omega) hx2 (by omega)) t v elem_w hv

/-- Writing `mem[hdr] := l.length` turns `TailListInv` into `Repr (.list t) l hdr`. -/
theorem tailListInv_finish {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {hb_list hdr : Nat} {l : List t.denote} {e_los cells : List Nat}
    {tail_slot hp_cur : Nat} {m0 m1 : Nat → Nat}
    (h : TailListInv w enc t hb_list hdr l e_los cells tail_slot hp_cur m0)
    (hfit : Fits w l.length) (hm1_hdr : m1 hdr = l.length)
    (hm1_other : ∀ x, x ≠ hdr → m1 x = m0 x) :
    Repr w enc hb_list hp_cur m1 (.list t) l hdr := by
  have hmono := h.mono_elo
  obtain ⟨hc, he, h0, hhb, hhdr, _, _, hord, hl0, hlinks, helem⟩ := h
  have hcp : ∀ k (hk : k < l.length), cellPtr m1 (m1 (hdr + 1)) k = cells[k]'(by omega) := by
    intro k hk; induction k with
    | zero => simp only [cellPtr]; rw [hm1_other (hdr + 1) (by omega)]; exact hl0 (by omega)
    | succ k ih =>
      rw [cellPtr_succ_right, ih (by omega)]
      have := hmono k (by omega); have := (hord k (by omega)).1
      rw [hm1_other (cells[k]'(by omega) + 1) (by omega)]; exact hlinks k hk
  refine ⟨h0, hhb, hhdr, hm1_hdr, hfit, fun k hk => ?_⟩
  rw [hcp k hk]
  have := hmono k hk; have := (hord k hk).1; have hci := (hord k hk).2.1
  refine ⟨by omega, hci, ?_⟩
  rw [hm1_other (cells[k]'(by omega)) (by omega)]
  exact Repr_mono w enc m1 (by omega : cells[k]'(by omega) ≤ hp_cur) t (l.get ⟨k, hk⟩) _
    (Repr_mono_hb (by omega : hb_list ≤ e_los[k]'(by omega)) t l[k] _
      (Repr_stable w enc (fun x hx1 _ => hm1_other x (by omega)) t l[k] _ (helem k hk)))

end TailList

/-! ## 3. Stream reader state (`ReadSt`), spine/scratch helpers, `readBit`, and `readRawBlob` -/

section ReadCore

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Stream-reader cursor state on input `bs_all` packed at `a = g_ptr + 1`, with spine + scratch
at `[hp0, hp0 + 30)` and dynamic allocations in `[hp0 + 30, regHp)`. -/
@[expose] def ReadSt (w dst fp hp0 a : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (S : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ hp0 + 30 ≤ c.data.regs regHp ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
  c.data.regs xA = a ∧ c.data.regs xS = S ∧
  c.data.mem (fp + dst) = hp0 ∧
  (∀ x, x < hp0 → x ≠ fp + dst → c.data.mem x = m0 x) ∧
  (∀ t (ht : t < bs_all.length), sb w m0 a t = bs_all[t]) ∧
  a + wordsFor w bs_all.length ≤ hp0 ∧
  fp + dst + 2 ≤ a

private theorem ReadSt.fp {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs S c) : c.data.regs regFp = fp := h.2.1
private theorem ReadSt.hp {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs S c) : hp0 + 30 ≤ c.data.regs regHp := h.2.2.1
private theorem ReadSt.xw {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs S c) : c.data.regs xW = w := h.2.2.2.1
private theorem ReadSt.s {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs S c) : c.data.regs xS = S := h.2.2.2.2.2.2.2.1
private theorem ReadSt.dst {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs S c) : c.data.mem (fp + dst) = hp0 := h.2.2.2.2.2.2.2.2.1
private theorem ReadSt.ahp {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs S c) : a + wordsFor w bs.length ≤ hp0 := h.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ReadSt.fpa {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs S c) : fp + dst + 2 ≤ a := h.2.2.2.2.2.2.2.2.2.2.2.2

private theorem readSt_goto {w dst fp hp0 a : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs_all : List Bool}
    {S : Nat} {c : RAMCfg numRegs} (pc' : Nat)
    (h : ReadSt w dst fp hp0 a m0 q0 bs_all S c) :
    ReadSt w dst fp hp0 a m0 q0 bs_all S (goto c pc') := h

private theorem readSt_sb {w dst fp hp0 a : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs_all : List Bool}
    {S : Nat} {c : RAMCfg numRegs} (hw : 0 < w)
    (h : ReadSt w dst fp hp0 a m0 q0 bs_all S c) {t : Nat} (ht : t < bs_all.length) :
    sb w c.data.mem a t = bs_all[t] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hlow, hsb0, ha_hp0, hfp_a⟩ := h
  have hdiv : t / w < wordsFor w bs_all.length := div_lt_wordsFor hw ht
  unfold sb
  rw [hlow (a + t / w) (by generalize t / w = q at hdiv ⊢; omega) (by generalize t / w = q at hdiv ⊢; omega)]
  exact hsb0 t ht

private theorem readSt_frame {w dst fp hp0 a : Nat} {m0 : Nat → Nat} {q0 : Nat}
    {bs_all : List Bool} {S S' : Nat} {c c' : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs_all S c)
    (hq : c'.queries = c.queries) (hFp : c'.data.regs regFp = c.data.regs regFp)
    (hHp : c.data.regs regHp ≤ c'.data.regs regHp) (hW : c'.data.regs xW = c.data.regs xW)
    (hM : c'.data.regs xMask = c.data.regs xMask) (hB : c'.data.regs xB = c.data.regs xB)
    (hA : c'.data.regs xA = c.data.regs xA) (hS : c'.data.regs xS = S')
    (hm : ∀ x, x < hp0 → c'.data.mem x = c.data.mem x) :
    ReadSt w dst fp hp0 a m0 q0 bs_all S' c' := by
  obtain ⟨hq0, hFp0, hHp0, hW0, hM0, hB0, hA0, _, hdst0, hlow0, hsb0, ha0, hfp0⟩ := h
  exact ⟨hq.trans hq0, hFp.trans hFp0, le_trans hHp0 hHp, hW.trans hW0, hM.trans hM0,
    hB.trans hB0, hA.trans hA0, hS, (hm _ (by omega)).trans hdst0,
    fun x hx hne => (hm x hx).trans (hlow0 x hx hne), hsb0, ha0, hfp0⟩

private def isReadReg (i : Fin numRegs) : Bool :=
  decide (i = regFp ∨ i = regHp ∨ i = xW ∨ i = xMask ∨ i = xB ∨ i = xA ∨ i = xS)

private def isReadNoHp (i : Fin numRegs) : Bool :=
  decide (i = regFp ∨ i = xW ∨ i = xMask ∨ i = xB ∨ i = xA ∨ i = xS)

private def isReadNoS (i : Fin numRegs) : Bool :=
  decide (i = regFp ∨ i = regHp ∨ i = xW ∨ i = xMask ∨ i = xB ∨ i = xA)

private theorem det_rd_noS {o : Nat} {P : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (code : List (RAMInstr numRegs)) (len : Nat) (hb : BlockAt p o code)
    (w dst fp hp0 a S S' : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hsafe : ∀ c, ReadSt w dst fp hp0 a m0 q0 bs_all S c → P c → SafeAll w code c)
    (hS' : ∀ c, ReadSt w dst fp hp0 a m0 q0 bs_all S c → P c → (execs code c).data.regs xS = S')
    (hpost : ∀ c, ReadSt w dst fp hp0 a m0 q0 bs_all S c → P c → Q c (execs code c))
    (hlen : code.length = len := by rfl)
    (hpr : progPreserves isReadNoS code = true := by rfl)
    (hns : progNoStore code = true := by rfl) :
    DetB (spec := spec) w M p o len
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S c ∧ P c) (execs code)
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S' c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧ Q c c') len :=
  (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) code o hb) hlen).mono'
    (fun c ⟨hR, hP⟩ => hsafe c hR hP)
    (fun c _ ⟨hR, hP⟩ _ =>
      have ⟨hq, hr⟩ := execs_preserves code c hpr
      have ⟨_, hm⟩ := execs_noStore code c hns
      ⟨readSt_frame hR hq (hr regFp rfl) (le_of_eq (hr regHp rfl).symm)
        (hr xW rfl) (hr xMask rfl) (hr xB rfl) (hr xA rfl) (hS' c hR hP)
        (fun x _ => congrFun hm x), hm, hr regHp rfl, hpost c hR hP⟩) (le_of_eq hlen)

private theorem det_rd_alloc {o : Nat} {P : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (code : List (RAMInstr numRegs)) (len : Nat) (hb : BlockAt p o code)
    (w dst fp hp0 a S : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hsafe : ∀ c, ReadSt w dst fp hp0 a m0 q0 bs_all S c → P c → SafeAll w code c)
    (hHp : ∀ c, ReadSt w dst fp hp0 a m0 q0 bs_all S c → P c → c.data.regs regHp ≤ (execs code c).data.regs regHp)
    (hLow : ∀ c, ReadSt w dst fp hp0 a m0 q0 bs_all S c → P c → ∀ x < hp0, (execs code c).data.mem x = c.data.mem x)
    (hpost : ∀ c, ReadSt w dst fp hp0 a m0 q0 bs_all S c → P c → Q c (execs code c))
    (hlen : code.length = len := by rfl)
    (hpr : progPreserves isReadNoHp code = true := by rfl) :
    DetB (spec := spec) w M p o len
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S c ∧ P c) (execs code)
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧ Q c c') len :=
  (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) code o hb) hlen).mono'
    (fun c ⟨hR, hP⟩ => hsafe c hR hP)
    (fun c _ ⟨hR, hP⟩ _ =>
      have ⟨hq, hr⟩ := execs_preserves code c hpr
      ⟨readSt_frame hR hq (hr regFp rfl) (hHp c hR hP) (hr xW rfl) (hr xMask rfl)
        (hr xB rfl) (hr xA rfl) ((hr xS rfl).trans hR.s) (hLow c hR hP), hpost c hR hP⟩) (le_of_eq hlen)

private theorem rd_readSt_det (o dst : Nat) (hb : BlockAt p o rdCode)
    (fp hp0 a S : Nat) (m0 m : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hw : 16 ≤ w) (ha_ok : a + wordsFor w bs_all.length ≤ hp0)
    (hS_lt : S < bs_all.length) (hfL : Fits w bs_all.length) (hfh0 : Fits w hp0) :
    DetB (spec := spec) w M p o 19
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S c ∧ c.data.mem = m) (execs rdCode)
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧ c'.data.mem = m ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9) 19 := by
  have hdiv : S / w < wordsFor w bs_all.length := div_lt_wordsFor (by omega) hS_lt
  exact (rd_det (spec := spec) (M := M) o hb a S hw (fits_mono hfh0 (by omega)) (fits_mono hfL (by omega))).mono'
    (fun _ ⟨hR, _⟩ => ⟨hR.xw, hR.2.2.2.2.1, hR.2.2.2.2.2.2.1, hR.s, hR.2.2.2.2.2.1⟩)
    (fun _ _ ⟨hR, hm⟩ ⟨hq, hm', hk, hu3⟩ =>
      ⟨readSt_frame hR hq (hk regFp (by decide)) (le_of_eq (hk regHp (by decide)).symm)
        (hk xW (by decide)) (hk xMask (by decide)) (hk xB (by decide)) (hk xA (by decide))
        ((hk xS (by decide)).trans hR.s) (fun x _ => congrFun hm' x),
       hm'.trans hm, hk, by rw [hu3, hm]⟩) le_rfl

private theorem det_param_readSt_lim
    {o len t dst fp hp0 a S0 hp_lim : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs_all : List Bool}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : ∀ (m_in : Nat → Nat) (h_in : Nat),
      h_in ≤ hp_lim → fp + dst + 2 ≤ a → a + wordsFor w bs_all.length ≤ hp0 → hp0 + 30 ≤ h_in →
      ∃ g, DetB (spec := spec) w M p o len
        (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧
          c.data.mem = m_in ∧ c.data.regs regHp = h_in) g Q t) :
    ∃ g, DetB (spec := spec) w M p o len
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) g Q t := by
  refine det_param _ (fun c => (c.data.mem, c.data.regs regHp))
    (fun mh c => (ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) ∧
      c.data.mem = mh.1 ∧ c.data.regs regHp = mh.2) _ (fun c hc => ⟨hc, rfl, rfl⟩) (fun ⟨m_in, h_in⟩ => ?_)
  by_cases hh : h_in ≤ hp_lim ∧ fp + dst + 2 ≤ a ∧ a + wordsFor w bs_all.length ≤ hp0 ∧ hp0 + 30 ≤ h_in
  · obtain ⟨g, hg⟩ := h m_in h_in hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
    exact ⟨g, hg.mono' (fun _ ⟨⟨hR, _⟩, hm, hhp⟩ => ⟨hR, hm, hhp⟩) (fun _ _ _ hq _ => hq) le_rfl⟩
  · exact det_vac_of fun _ ⟨⟨hR, hle⟩, _, hhp⟩ => by dsimp only at hhp; exact hh ⟨hhp ▸ hle, hR.fpa, hR.ahp, hhp ▸ hR.hp⟩

/-- Fixed-length 4-instruction offset add `r := r + off` for `off ≤ 30` (`0` wide bits!). -/
@[expose] def addOff30Code (r tmp : Fin numRegs) (off : Nat) : List (RAMInstr numRegs) :=
  [.const tmp (min off 15), .bin .add r r tmp, .const tmp (off - 15), .bin .add r r tmp]

/-- Load `d := mem[hp0 + off]` (`8` instructions, `d ≠ u4`). -/
@[expose] def loadHp0OffCode (dst : Nat) (d : Fin numRegs) (off : Nat) : List (RAMInstr numRegs) :=
  [.const d dst, .bin .add d regFp d, .load d d] ++ addOff30Code d u4 off ++ [.load d d]

/-- Store `mem[hp0 + off] := s` (`8` instructions, `s ≠ u1`, `s ≠ u4`). -/
@[expose] def storeHp0OffCode (dst : Nat) (s : Fin numRegs) (off : Nat) :
    List (RAMInstr numRegs) :=
  [.const u1 dst, .bin .add u1 regFp u1, .load u1 u1] ++ addOff30Code u1 u4 off ++ [.store u1 s]

/-- Setup for `ghostStateSplitFin` (`20` instructions, `0` wide bits). -/
@[expose] def splitSetupCode (w dst : Nat) : List (RAMInstr numRegs) :=
  [.const u4 1,
   .const u1 dst,
   .bin .add u1 regFp u1,
   .store u1 regHp,
   .bin .add u2 u1 u4,
   .load xA u2,
   .bin .add xA xA u4,
   .const xS 0,
   .const xW w,
   .bin .sub xMask xW u4,
   .bin .shiftLeft u2 u4 xMask,
   .bin .sub xMask u2 u4,
   .bin .add xMask u2 xMask,
   .const xB 9,
   .bin .shiftLeft xB u4 xB,
   .bin .sub xB xB u4] ++
  addOff30Code regHp u2 30

@[simp] theorem addOff30Code_length (r tmp : Fin numRegs) (off : Nat) : (addOff30Code r tmp off).length = 4 := rfl
@[simp] theorem loadHp0OffCode_length (dst : Nat) (d : Fin numRegs) (off : Nat) : (loadHp0OffCode dst d off).length = 8 := rfl
@[simp] theorem storeHp0OffCode_length (dst : Nat) (s : Fin numRegs) (off : Nat) : (storeHp0OffCode dst s off).length = 8 := rfl
@[simp] theorem splitSetupCode_length (w dst : Nat) : (splitSetupCode w dst).length = 20 := rfl

set_option linter.unusedSimpArgs false in
private theorem loadHp0Off_det (o dst off : Nat) (d : Fin numRegs)
    (hb : BlockAt p o (loadHp0OffCode dst d off))
    (fp hp0 a : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (S : Nat)
    (hw : 16 ≤ w) (hoff : off ≤ 30) (hd_fp : Fits w (fp + dst)) (hfh0 : Fits w (hp0 + 30))
    (hd_ne : d ≠ regFp ∧ d ≠ regHp ∧ d ≠ xW ∧ d ≠ xMask ∧ d ≠ xB ∧ d ≠ xA ∧ d ≠ xS ∧ d ≠ u4 := by decide) :
    DetB (spec := spec) w M p o 8 (ReadSt w dst fp hp0 a m0 q0 bs_all S)
      (execs (loadHp0OffCode dst d off))
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs d = c.data.mem (hp0 + off) ∧
        ∀ i : Fin numRegs, i ≠ d → i ≠ u4 → c'.data.regs i = c.data.regs i) 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hd_ne
  have h1s := h1.symm; have h8s := h8.symm
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (loadHp0OffCode dst d off) o hb).mono'
    (fun c hR => by
      gsafe [loadHp0OffCode, addOff30Code, List.cons_append, List.nil_append, h1, h1s, h8, h8s, hR.fp, hR.dst]
      exact ⟨fits_mono hd_fp (by omega), hd_fp, fits_two_pow_le hw (by omega),
        fits_mono hfh0 (by omega), fits_two_pow_le hw (by omega), fits_mono hfh0 (by omega)⟩)
    (fun c _ hR _ => by
      have heq_off : hp0 + min off 15 + (off - 15) = hp0 + off := by omega
      have hregs : ∀ i : Fin numRegs, i ≠ d → i ≠ u4 →
          (execs (loadHp0OffCode dst d off) c).data.regs i = c.data.regs i := fun i hid hi4 => by
        gsimp [loadHp0OffCode, addOff30Code, List.cons_append, List.nil_append, hid, hi4]
      have hmem : (execs (loadHp0OffCode dst d off) c).data.mem = c.data.mem := by
        simp [loadHp0OffCode, addOff30Code, exec, set_mem]
      exact ⟨readSt_frame hR (by simp [loadHp0OffCode, addOff30Code])
          (hregs regFp h1.symm (by decide)) (le_of_eq (hregs regHp h2.symm (by decide)).symm)
          (hregs xW h3.symm (by decide)) (hregs xMask h4.symm (by decide))
          (hregs xB h5.symm (by decide)) (hregs xA h6.symm (by decide))
          ((hregs xS h7.symm (by decide)).trans hR.s) (fun x _ => congrFun hmem x),
        hmem, hregs regHp h2.symm (by decide),
        by gsimp [loadHp0OffCode, addOff30Code, List.cons_append, List.nil_append, h1, h1s, h8, h8s, hR.fp, hR.dst, heq_off],
        hregs⟩) le_rfl

set_option linter.unusedSimpArgs false in
private theorem storeHp0Off_det (o dst off : Nat) (s : Fin numRegs)
    (hb : BlockAt p o (storeHp0OffCode dst s off))
    (fp hp0 a : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (S : Nat)
    (hw : 16 ≤ w) (hoff : off < 30) (hd_fp : Fits w (fp + dst)) (hfh0 : Fits w (hp0 + 30))
    (hs_ne : s ≠ u1 ∧ s ≠ u4 := by decide) :
    DetB (spec := spec) w M p o 8 (ReadSt w dst fp hp0 a m0 q0 bs_all S)
      (execs (storeHp0OffCode dst s off))
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧
        c'.data.mem = Function.update c.data.mem (hp0 + off) (c.data.regs s) ∧
        c'.data.regs regHp = c.data.regs regHp ∧
        ∀ i : Fin numRegs, i ≠ u1 → i ≠ u4 → c'.data.regs i = c.data.regs i) 8 := by
  obtain ⟨hs1, hs4⟩ := hs_ne
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (storeHp0OffCode dst s off) o hb).mono'
    (fun c hR => by
      gsafe [storeHp0OffCode, addOff30Code, List.cons_append, List.nil_append, hR.fp, hR.dst]
      exact ⟨fits_mono hd_fp (by omega), hd_fp, fits_two_pow_le hw (by omega),
        fits_mono hfh0 (by omega), fits_two_pow_le hw (by omega), fits_mono hfh0 (by omega)⟩)
    (fun c _ hR _ => by
      have heq_off : hp0 + min off 15 + (off - 15) = hp0 + off := by omega
      have hregs : ∀ i : Fin numRegs, i ≠ u1 → i ≠ u4 →
          (execs (storeHp0OffCode dst s off) c).data.regs i = c.data.regs i := fun i h1 h4 => by
        gsimp [storeHp0OffCode, addOff30Code, List.cons_append, List.nil_append, h1, h4]
      have hmem : (execs (storeHp0OffCode dst s off) c).data.mem =
          Function.update c.data.mem (hp0 + off) (c.data.regs s) := by
        gsimp [storeHp0OffCode, addOff30Code, List.cons_append, List.nil_append, hs1, hs4, hR.fp, hR.dst, heq_off]
      exact ⟨readSt_frame hR (by simp [storeHp0OffCode, addOff30Code])
          (hregs regFp (by decide) (by decide)) (le_of_eq (hregs regHp (by decide) (by decide)).symm)
          (hregs xW (by decide) (by decide)) (hregs xMask (by decide) (by decide))
          (hregs xB (by decide) (by decide)) (hregs xA (by decide) (by decide))
          ((hregs xS (by decide) (by decide)).trans hR.s)
          (fun x hx => by rw [hmem, Function.update_of_ne (by omega)]),
        hmem, hregs regHp (by decide) (by decide), hregs⟩) le_rfl

private theorem stepXS1_det (o dst : Nat) (hb : BlockAt p o [.const u5 1, .bin .add xS xS u5])
    (fp hp0 a S : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hw : 16 ≤ w) (hfS1 : Fits w (S + 1)) :
    DetB (spec := spec) w M p o 2 (ReadSt w dst fp hp0 a m0 q0 bs_all S)
      (execs [.const u5 1, .bin .add xS xS u5])
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S + 1) c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp) 2 :=
  (det_rd_noS (spec := spec) (M := M) (P := fun _ => True) (Q := fun _ _ => True)
    [.const u5 1, .bin .add xS xS u5] 2 hb w dst fp hp0 a S (S + 1) m0 q0 bs_all
    (fun c hR _ => by gsafe [hR.s]; exact ⟨fits_two_pow_le hw (by norm_num), hfS1⟩)
    (fun c hR _ => by gsimp [hR.s]) (fun _ _ _ => trivial)).mono'
    (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) le_rfl

private theorem storeXDXE_det (o dst : Nat) (hb : BlockAt p o [.store xD xE])
    (fp hp0 a S addr val : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (haddr : hp0 + 30 ≤ addr) :
    DetB (spec := spec) w M p o 1
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S c ∧ c.data.regs xD = addr ∧ c.data.regs xE = val)
      (execs [.store xD xE])
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧
        c'.data.regs regHp = c.data.regs regHp ∧ c'.data.mem = Function.update c.data.mem addr val) 1 :=
  det_rd_alloc (spec := spec) (M := M) (P := fun c => c.data.regs xD = addr ∧ c.data.regs xE = val)
    (Q := fun c c' => c'.data.regs regHp = c.data.regs regHp ∧ c'.data.mem = Function.update c.data.mem addr val)
    [.store xD xE] 1 hb w dst fp hp0 a S m0 q0 bs_all
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => le_rfl)
    (fun c _ ⟨hD, hE⟩ x hx => by rw [execs_cons, execs_nil]; simp [exec, hD, hE, Function.update_of_ne (by omega : x ≠ addr)])
    (fun c _ ⟨hD, hE⟩ => ⟨rfl, by simp [exec, hD, hE]⟩)

private theorem load2Hp0_det (o dst off1 off2 : Nat) (d1 d2 : Fin numRegs)
    (hb : BlockAt p o (loadHp0OffCode dst d1 off1 ++ loadHp0OffCode dst d2 off2))
    (fp hp0 a : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (S : Nat)
    (hw : 16 ≤ w) (ho1 : off1 ≤ 30) (ho2 : off2 ≤ 30) (hd_fp : Fits w (fp + dst))
    (hfh0 : Fits w (hp0 + 30)) (hd12 : d1 ≠ d2 := by decide)
    (hd1 : d1 ≠ regFp ∧ d1 ≠ regHp ∧ d1 ≠ xW ∧ d1 ≠ xMask ∧ d1 ≠ xB ∧ d1 ≠ xA ∧ d1 ≠ xS ∧ d1 ≠ u4 := by decide)
    (hd2 : d2 ≠ regFp ∧ d2 ≠ regHp ∧ d2 ≠ xW ∧ d2 ≠ xMask ∧ d2 ≠ xB ∧ d2 ≠ xA ∧ d2 ≠ xS ∧ d2 ≠ u4 := by decide) :
    ∃ g, DetB (spec := spec) w M p o 16 (ReadSt w dst fp hp0 a m0 q0 bs_all S) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs d1 = c.data.mem (hp0 + off1) ∧ c'.data.regs d2 = c.data.mem (hp0 + off2) ∧
        ∀ i : Fin numRegs, i ≠ d1 → i ≠ d2 → i ≠ u4 → c'.data.regs i = c.data.regs i) 16 :=
  ⟨_, (DetB.len_eq (len' := 16) (det_seq
    (loadHp0Off_det o dst off1 d1 hb.left fp hp0 a m0 q0 bs_all S hw ho1 hd_fp hfh0 hd1)
    (loadHp0Off_det (o + 8) dst off2 d2 hb.right fp hp0 a m0 q0 bs_all S hw ho2 hd_fp hfh0 hd2)
    (fun _ _ _ h => h.1)) rfl).mono' (fun _ h => h)
    (fun _ _ _ ⟨⟨_, hm1, hh1, hD1, hk1⟩, ⟨hR2, hm2, hh2, hD2, hk2⟩⟩ =>
      ⟨hR2, hm2.trans hm1, hh2.trans hh1, by rw [hk2 d1 hd12 hd1.2.2.2.2.2.2.2, hD1],
       by rw [hD2, hm1], fun i hi1 hi2 hi4 => by rw [hk2 i hi2 hi4, hk1 i hi1 hi4]⟩) le_rfl⟩

private theorem store2Hp0_det (o dst off1 off2 : Nat) (s1 s2 : Fin numRegs)
    (hb : BlockAt p o (storeHp0OffCode dst s1 off1 ++ storeHp0OffCode dst s2 off2))
    (fp hp0 a : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (S : Nat)
    (hw : 16 ≤ w) (ho1 : off1 < 30) (ho2 : off2 < 30) (hd_fp : Fits w (fp + dst))
    (hfh0 : Fits w (hp0 + 30)) (hs1 : s1 ≠ u1 ∧ s1 ≠ u4 := by decide) (hs2 : s2 ≠ u1 ∧ s2 ≠ u4 := by decide) :
    ∃ g, DetB (spec := spec) w M p o 16 (ReadSt w dst fp hp0 a m0 q0 bs_all S) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧
        c'.data.mem = Function.update (Function.update c.data.mem (hp0 + off1) (c.data.regs s1))
          (hp0 + off2) (c.data.regs s2) ∧
        c'.data.regs regHp = c.data.regs regHp ∧
        ∀ i : Fin numRegs, i ≠ u1 → i ≠ u4 → c'.data.regs i = c.data.regs i) 16 :=
  ⟨_, (DetB.len_eq (len' := 16) (det_seq
    (storeHp0Off_det o dst off1 s1 hb.left fp hp0 a m0 q0 bs_all S hw ho1 hd_fp hfh0 hs1)
    (storeHp0Off_det (o + 8) dst off2 s2 hb.right fp hp0 a m0 q0 bs_all S hw ho2 hd_fp hfh0 hs2)
    (fun _ _ _ h => h.1)) rfl).mono' (fun _ h => h)
    (fun _ _ _ ⟨⟨_, hm1, hh1, hk1⟩, ⟨hR2, hm2, hh2, hk2⟩⟩ =>
      ⟨hR2, by rw [hm2, hm1, hk1 s2 hs2.1 hs2.2], hh2.trans hh1,
       fun i hi1 hi4 => (hk2 i hi1 hi4).trans (hk1 i hi1 hi4)⟩) le_rfl⟩

set_option linter.unusedSimpArgs false in
theorem splitSetup_det (o w_arg dst : Nat) (hb : BlockAt p o (splitSetupCode w_arg dst))
    (fp hp0 hb_base g_ptr : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hw : 16 ≤ w) (hw_eq : w_arg = w) (hfp_hb : fp + dst + 2 ≤ hb_base)
    (hblob : BlobAt w m0 hb_base hp0 g_ptr bs_all) (hslot1 : m0 (fp + (dst + 1)) = g_ptr)
    (hfh0 : Fits w (hp0 + 30)) :
    DetB (spec := spec) w M p o 20
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp0 ∧ c.data.mem = m0)
      (execs (splitSetupCode w_arg dst))
      (fun _ c' => ReadSt w dst fp hp0 (g_ptr + 1) m0 q0 bs_all 0 c' ∧
        c'.data.regs regHp = hp0 + 30 ∧ ∀ x, x ≠ fp + dst → c'.data.mem x = m0 x) 20 := by
  subst w_arg; obtain ⟨_, hgp_hb, hgp_hp0, hunp⟩ := hblob
  have hslot1_if : (if fp + dst + 1 = fp + dst then hp0 else m0 (fp + dst + 1)) = g_ptr := by
    rw [ite_eq_right_iff.mpr (by omega), show fp + dst + 1 = fp + (dst + 1) by omega, hslot1]
  have hpow : 1 <<< (w - 1) = 2 ^ (w - 1) := by simp [Nat.shiftLeft_eq]
  have hpw1 : Fits w (2 ^ (w - 1)) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmask_eq : (2 ^ (w - 1) - 1) + 2 ^ (w - 1) = 2 ^ w - 1 := by
    have h2 : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
      (conv_lhs => rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]); omega
    have : 1 ≤ 2 ^ (w - 1) := Nat.one_le_pow _ _ (by norm_num); omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (splitSetupCode w dst) o hb).mono'
    (fun c ⟨_, hF, hH, hm⟩ => by
      gsafe [splitSetupCode, addOff30Code, List.cons_append, List.nil_append, hF, hH, hm, hslot1_if,
        hpow, Nat.add_comm (2 ^ (w - 1)) (2 ^ (w - 1) - 1), hmask_eq]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh0 (by omega), fits_mono hfh0 (by omega),
        fits_mono hfh0 (by omega), fits_mono hfh0 (by omega), fits_two_pow_le hw (by norm_num),
        Nat.lt_two_pow_self, fits_mono Nat.lt_two_pow_self (by omega), hpw1, fits_mono hpw1 (by omega),
        Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) (by omega), fits_two_pow_le hw (by norm_num),
        fits_two_pow_le hw (by omega), fits_two_pow_le hw (by omega), fits_two_pow_le hw (by norm_num),
        fits_mono hfh0 (by omega), fits_two_pow_le hw (by norm_num), fits_mono hfh0 (by omega)⟩)
    (fun c _ ⟨hq0', hF, hH, hm⟩ _ => by
      have hmem : (execs (splitSetupCode w dst) c).data.mem = Function.update m0 (fp + dst) hp0 := by
        gsimp [splitSetupCode, addOff30Code, List.cons_append, List.nil_append, hF, hH, hm]
      have hH' : (execs (splitSetupCode w dst) c).data.regs regHp = hp0 + 30 := by
        gsimp [splitSetupCode, addOff30Code, List.cons_append, List.nil_append, hH]; omega
      exact ⟨⟨by simp [splitSetupCode, addOff30Code, hq0'],
        by gsimp [splitSetupCode, addOff30Code, List.cons_append, List.nil_append, hF],
        by omega,
        by gsimp [splitSetupCode, addOff30Code, List.cons_append, List.nil_append],
        by gsimp [splitSetupCode, addOff30Code, List.cons_append, List.nil_append, hpow]; omega,
        by gsimp [splitSetupCode, addOff30Code, List.cons_append, List.nil_append],
        by gsimp [splitSetupCode, addOff30Code, List.cons_append, List.nil_append, hF, hH, hm, hslot1_if],
        by gsimp [splitSetupCode, addOff30Code, List.cons_append, List.nil_append],
        by rw [hmem, Function.update_self],
        fun x _ hne => by rw [hmem, Function.update_of_ne hne],
        (unpackWords_eq_iff_sb (by omega) m0 (g_ptr + 1) bs_all).mp hunp, hgp_hp0, by omega⟩,
        hH', fun x hne => by rw [hmem, Function.update_of_ne hne]⟩) le_rfl

/-- Read 1 bit at `xS` into `u3` (`0` or `1`) and step `xS += 1` (`22` instructions). -/
@[expose] def readBitCode : List (RAMInstr numRegs) :=
  rdCode ++ [.const u4 1, .bin .and u3 u3 u4, .bin .add xS xS u4]

@[simp] theorem readBitCode_length : readBitCode.length = 22 := rfl

private theorem readBit_det (o dst : Nat) (hb : BlockAt p o readBitCode)
    (fp hp0 a : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (S : Nat)
    (hw : 16 ≤ w) (hS_lt : S < bs_all.length) (hfL : Fits w bs_all.length) (hfh0 : Fits w hp0) :
    ∃ g, DetB (spec := spec) w M p o 22 (ReadSt w dst fp hp0 a m0 q0 bs_all S) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S + 1) c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = (if bs_all[S]'hS_lt then 1 else 0) ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c'.data.regs i = c.data.regs i) 22 := by
  refine det_param _ (fun c => c.data.mem)
    (fun m c => ReadSt w dst fp hp0 a m0 q0 bs_all S c ∧ c.data.mem = m) _ (fun c hc => ⟨hc, rfl⟩) (fun m => ?_)
  by_cases ha_ok : a + wordsFor w bs_all.length ≤ hp0
  swap; · exact det_vac_of fun _ hc => ha_ok hc.1.ahp
  let gv := rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9
  have hR := rd_readSt_det (spec := spec) (M := M) o dst hb.left fp hp0 a S m0 m q0 bs_all hw ha_ok hS_lt hfL hfh0
  have hT := det_rd_noS (spec := spec) (M := M) (P := fun c => c.data.regs u3 = gv)
    (Q := fun c c' => c'.data.regs u3 = (gv &&& 1) ∧ ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c'.data.regs i = c.data.regs i)
    [.const u4 1, .bin .and u3 u3 u4, .bin .add xS xS u4] 3 (by simpa [readBitCode] using hb.right)
    w dst fp hp0 a S (S + 1) m0 q0 bs_all
    (fun c hR hu3 => by
      gsafe [hu3, hR.s]
      exact ⟨fits_two_pow_le hw (by norm_num), lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num)),
        fits_mono hfL (by omega)⟩)
    (fun c hR _ => by gsimp [hR.s])
    (fun c _ hu3 => ⟨by gsimp [hu3], fun i hi hne => by
      have h13 : i ≠ u3 := fun h => by subst h; simp at hi
      have h14 : i ≠ u4 := fun h => by subst h; simp at hi
      gsimp [hne, h13, h14]⟩)
  exact ⟨_, (DetB.len_eq (len' := 22) (det_seq hR hT (fun _ _ _ h => ⟨h.1, h.2.2.2⟩)) rfl).mono' (fun _ h => h)
    (fun _ _ ⟨hR0, hm⟩ ⟨⟨_, hm1, hk1, _⟩, ⟨hR2, hm2, _, hu3, hk2⟩⟩ _ =>
      have hbit : gv &&& 1 = (if bs_all[S]'hS_lt then 1 else 0) := by
        rw [and_one_of_testBit, rdVal_sb (by omega) m a S 9 0 (by omega) (by omega), Nat.add_zero, ← hm, readSt_sb (by omega) hR0 hS_lt]
      ⟨hR2, by rw [hm2, hm1, hm], hu3.trans hbit, fun i hi hne => (hk2 i hi hne).trans (hk1 i hi)⟩) le_rfl⟩

/-- Read 1 bit at `xS` and store `0/1` into spine slot `hp0 + slot` (`30` instructions). -/
@[expose] def readBitToSpineCode (dst slot : Nat) : List (RAMInstr numRegs) :=
  readBitCode ++ storeHp0OffCode dst u3 slot

@[simp] theorem readBitToSpineCode_length (dst slot : Nat) : (readBitToSpineCode dst slot).length = 30 := rfl

theorem readBitToSpine_det (o dst slot : Nat) (hb : BlockAt p o (readBitToSpineCode dst slot))
    (fp hp0 a : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (S : Nat)
    (hw : 16 ≤ w) (hslot : slot < 30) (hS_lt : S < bs_all.length)
    (hfL : Fits w bs_all.length) (hfh0 : Fits w (hp0 + 30)) :
    ∃ g, DetB (spec := spec) w M p o 30 (ReadSt w dst fp hp0 a m0 q0 bs_all S) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S + 1) c' ∧
        c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.mem (hp0 + slot) = (if bs_all[S]'hS_lt then 1 else 0) ∧
        ∀ x, x ≠ hp0 + slot → c'.data.mem x = c.data.mem x) 30 := by
  by_cases hfp_ok : fp + dst + 2 ≤ a ∧ a + wordsFor w bs_all.length ≤ hp0
  swap; · exact det_vac_of fun _ hc => hfp_ok ⟨hc.fpa, hc.ahp⟩
  obtain ⟨gB, hgB⟩ := readBit_det (spec := spec) (M := M) o dst hb.left fp hp0 a m0 q0 bs_all S hw hS_lt hfL (fits_mono hfh0 (by omega))
  have hS := storeHp0Off_det (spec := spec) (M := M) (o + 22) dst slot u3 (by simpa [readBitToSpineCode] using hb.right)
    fp hp0 a m0 q0 bs_all (S + 1) hw hslot (fits_mono hfh0 (by omega)) hfh0
  exact ⟨_, (DetB.len_eq (len' := 30) (det_seq hgB hS (fun _ _ _ h => h.1)) rfl).mono' (fun _ h => h)
    (fun _ _ _ ⟨⟨_, hm1, hu3, hk1⟩, ⟨hR2, hm2, hH2, _⟩⟩ =>
      ⟨hR2, hH2.trans (hk1 regHp (by decide) (by decide)), by rw [hm2, Function.update_self, hu3],
       fun x hne => by rw [hm2, Function.update_of_ne hne, hm1]⟩) le_rfl⟩

/-! ### `readRawBlobCode` (`shift ∈ {5, 8}`: `U32` or `PK`/`IdKey`/`BV256` raw blob reader) -/

@[expose] def readRawSegLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xP xE) (oL + 42) :: rawBodyCode ++ [.jump oL]

@[expose] def readRawBlobCode (shift o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 1,
   .const u5 shift,
   .bin .shiftLeft xE u4 u5,
   .store regHp xE,
   .bin .add xD regHp u4,
   .const xP 0,
   .store xD xP] ++
  readRawSegLoop (o + 7) ++
  [.copy xF regHp,
   .const u4 1,
   .bin .sub u3 xE u4,
   .bin .div u3 u3 xW,
   .const u4 2,
   .bin .add regHp regHp u4,
   .bin .add regHp regHp u3]

@[simp] theorem readRawSegLoop_length (oL : Nat) : (readRawSegLoop oL).length = 42 := rfl
@[simp] theorem readRawBlobCode_length (shift o : Nat) : (readRawBlobCode shift o).length = 56 := rfl

/-- Invariant of `readRawSegLoop` with `k` of `N` bytes remaining. -/
@[expose] def ReadRawInv (w dst fp hp0 a h S0 N : Nat) (m0 m_pre : Nat → Nat) (q0 : Nat)
    (bs_all blob_bs : List Bool) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ N ∧ blob_bs.length = 8 * N ∧
  ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 8 * (N - k)) c ∧
  c.data.regs regHp = h ∧ c.data.regs xD = h + 1 ∧
  c.data.regs xP = 8 * (N - k) ∧ c.data.regs xE = 8 * N ∧ c.data.mem h = 8 * N ∧
  (∀ x, x < h → c.data.mem x = m_pre x) ∧
  (∀ t, t < 8 * (N - k) → sb w c.data.mem (h + 1) t = blob_bs.getD t false) ∧
  c.data.mem (h + 1 + 8 * (N - k) / w) < 2 ^ (8 * (N - k) % w)

private theorem memW_lt {w : Nat} (m : Nat → Nat) {d P v x : Nat} (hx : x < d) :
    memW w m d P v x = m x :=
  memW_other m d P v x (by generalize P / w = q; omega) (by generalize P / w = q; omega)

private theorem readRawSegLoop_det (oL dst : Nat) (hb : BlockAt p oL (readRawSegLoop oL))
    (fp hp0 a h S0 N : Nat) (m0 m_pre : Nat → Nat) (q0 : Nat) (bs_all blob_bs : List Bool)
    (hw : 16 ≤ w) (hblob_len : blob_bs.length = 8 * N) (hS_end : S0 + 8 * N ≤ bs_all.length)
    (hblob_eq : ∀ t (ht : t < 8 * N), blob_bs[t]'(by omega) = bs_all[S0 + t]'(by omega))
    (hfL : Fits w bs_all.length) (hf8N : Fits w (8 * N)) (hfh : Fits w (h + 1 + (8 * N) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p oL 42
      (ReadRawInv w dst fp hp0 a h S0 N m0 m_pre q0 bs_all blob_bs N) g
      (fun _ c' => ReadRawInv w dst fp hp0 a h S0 N m0 m_pre q0 bs_all blob_bs 0 c') (N * 42 + 1) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hbr, hj, hbody⟩ := blockAt_while_parts (lb := 40) hb rfl
  have hbEF : BlockAt p (oL + 1 + 22) (emitFieldCode 8) := by simpa [rawBodyCode, Nat.add_assoc] using hbody.left.right
  have hB : ∀ k, ∃ gB, DetB (spec := spec) w M p (oL + 1) 40
      (ReadRawInv w dst fp hp0 a h S0 N m0 m_pre q0 bs_all blob_bs (k + 1)) gB
      (fun _ c' => ReadRawInv w dst fp hp0 a h S0 N m0 m_pre q0 bs_all blob_bs k c') 40 := by
    intro k; by_cases hk : k + 1 ≤ N
    swap; · exact det_vac_of fun _ hc => hk hc.1
    refine det_param _ (fun c => c.data.mem)
      (fun m c => ReadRawInv w dst fp hp0 a h S0 N m0 m_pre q0 bs_all blob_bs (k + 1) c ∧ c.data.mem = m) _
      (fun c hc => ⟨hc, rfl⟩) (fun m => ?_)
    by_cases ha_ok : a + wordsFor w bs_all.length ≤ hp0 ∧ hp0 + 30 ≤ h
    swap; · exact det_vac_of fun _ ⟨hc, _⟩ => ha_ok ⟨hc.2.2.1.ahp, hc.2.2.2.1 ▸ hc.2.2.1.hp⟩
    obtain ⟨ha_ok1, ha_ok2⟩ := ha_ok
    set j := N - (k + 1); set S := S0 + 8 * j; set P := 8 * j
    set gv := rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9
    have hdiv_S : S / w < wordsFor w bs_all.length := div_lt_wordsFor hw0 (by omega)
    have hle_div := Nat.div_le_div_right (c := w) (show P ≤ 8 * N by omega)
    have h1 := (rd_readSt_det (spec := spec) (M := M) (oL + 1) dst hbody.left.left.left fp hp0 a S m0 m q0 bs_all
      hw ha_ok1 (by omega) hfL (fits_mono hfh (by generalize (8 * N) / w = q; omega))).mono'
      (Pre' := fun c => ReadRawInv w dst fp hp0 a h S0 N m0 m_pre q0 bs_all blob_bs (k + 1) c ∧ c.data.mem = m)
      (Q' := fun c c' => (ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧ c'.data.mem = m ∧ Keep c c' ∧
        c'.data.regs u3 = gv) ∧ ReadRawInv w dst fp hp0 a h S0 N m0 m_pre q0 bs_all blob_bs (k + 1) c ∧ c.data.mem = m)
      (fun _ ⟨hI, hm⟩ => ⟨hI.2.2.1, hm⟩) (fun _ _ h hq => ⟨hq, h⟩) le_rfl
    have h2 : DetB (spec := spec) w M p (oL + 20) 3 (fun c => c.data.regs xB = 511 ∧ c.data.regs u3 = gv)
        (execs mask8Code) (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
          c'.data.regs u3 = (gv &&& 255) ∧ Keep c c') 3 := by
      have h511 : (511 : Nat) >>> 1 = 255 := by decide
      refine (det_straight (spec := spec) (w := w) (M := M) (p := p) mask8Code (oL + 20)
        (by simpa [rawBodyCode, Nat.add_assoc] using hbody.left.left.right)).mono'
        (fun c ⟨hB, hu3⟩ => by
          gsafe [mask8Code, hB, hu3, h511]
          exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num),
            lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num))⟩)
        (fun c _ ⟨hB, hu3⟩ _ => ⟨by simp [mask8Code], rfl, by gsimp [mask8Code, hB, hu3, h511], fun i hi => by
          have h13 : i ≠ u3 := fun h => by subst h; simp at hi
          have h14 : i ≠ u4 := fun h => by subst h; simp at hi
          have h15 : i ≠ u5 := fun h => by subst h; simp at hi
          gsimp [mask8Code, h13, h14, h15]⟩) le_rfl
    have h3 := wr_det (spec := spec) (M := M) (oL + 23) (by simpa [Nat.add_assoc] using hbEF.left) (h + 1) P (gv &&& 255) hw
      (lt_of_le_of_lt Nat.and_le_right (by norm_num))
      (fits_mono hfh (by generalize (8 * N) / w = q2 at hfh hle_div; generalize P / w = q1 at hle_div ⊢; omega))
      (fits_mono hf8N (by omega))
    have h4 := dstep_det (spec := spec) (M := M) (oL + 37) (by simpa [emitFieldCode, dstepCode, Nat.add_assoc] using hbEF.right) P hw (fits_mono hf8N (by omega))
    have h5 := det_rd_noS (spec := spec) (M := M) (P := fun _ => True)
      (Q := fun c c' => ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c'.data.regs i = c.data.regs i)
      stepS8Code 2 (by simpa [rawBodyCode, emitFieldCode, mask8Code, Nat.add_assoc] using hbody.right)
      w dst fp hp0 a S (S + 8) m0 q0 bs_all
      (fun c hR _ => by gsafe [stepS8Code, hR.s]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfL (by omega)⟩)
      (fun c hR _ => by gsimp [stepS8Code, hR.s])
      (fun c _ _ i hi hne => by
        have h15 : i ≠ u5 := fun h => by subst h; simp at hi
        gsimp [stepS8Code, hne, h15])
    have h12 := det_seq h1 h2 (fun _ _ _ ⟨⟨hR1, _, _, hu3⟩, _⟩ => ⟨hR1.2.2.2.2.2.1, hu3⟩)
    have h123 := det_seq (DetB.len_eq (len' := 22) h12 rfl) h3 (fun _ _ _ ⟨⟨⟨hR1, hm1, hk1, _⟩, hI, hm⟩, ⟨_, hm2, hu3, hk2⟩⟩ =>
      ⟨by rw [hk2 xW (by decide)]; exact hR1.xw, by rw [hk2 xD (by decide), hk1 xD (by decide)]; exact hI.2.2.2.2.1,
       by rw [hk2 xP (by decide), hk1 xP (by decide)]; exact hI.2.2.2.2.2.1, hu3,
       by rw [hm2, hm1, ← hm]; exact hI.2.2.2.2.2.2.2.2.2.2⟩)
    have h1234 := det_seq (DetB.len_eq (len' := 36) h123 rfl) h4 (fun _ _ _ ⟨⟨⟨⟨_, _, hk1, _⟩, hI, _⟩, ⟨_, _, _, hk2⟩⟩, ⟨_, _, hk3⟩⟩ =>
      by rw [hk3 xP (by decide), hk2 xP (by decide), hk1 xP (by decide)]; exact hI.2.2.2.2.2.1)
    have hAll := DetB.len_eq (len' := 40) (det_seq (DetB.len_eq (len' := 38) h1234 rfl) h5 (fun _ _ _
      ⟨⟨⟨⟨⟨hR1, hm1, _, _⟩, hI, hm⟩, ⟨hq2, hm2, _, hk2⟩⟩, ⟨hq3, hm3, hk3⟩⟩, ⟨hq4, hm4, _, hk4⟩⟩ =>
      ⟨readSt_frame hR1 (by rw [hq4, hq3, hq2])
        (by rw [hk4 regFp (by decide) (by decide), hk3 regFp (by decide), hk2 regFp (by decide)])
        (by rw [hk4 regHp (by decide) (by decide), hk3 regHp (by decide), hk2 regHp (by decide)])
        (by rw [hk4 xW (by decide) (by decide), hk3 xW (by decide), hk2 xW (by decide)])
        (by rw [hk4 xMask (by decide) (by decide), hk3 xMask (by decide), hk2 xMask (by decide)])
        (by rw [hk4 xB (by decide) (by decide), hk3 xB (by decide), hk2 xB (by decide)])
        (by rw [hk4 xA (by decide) (by decide), hk3 xA (by decide), hk2 xA (by decide)])
        (by rw [hk4 xS (by decide) (by decide), hk3 xS (by decide), hk2 xS (by decide)]; exact hR1.s)
        (fun x hx => by rw [hm4, hm3, hm2, hm1, memW_lt m (by omega)]), trivial⟩)) rfl
    refine ⟨_, hAll.mono' (fun _ h => h) (fun c _ ⟨hI0, hm0_eq⟩
      ⟨⟨⟨⟨⟨⟨_, hm1, hk1, _⟩, _, _⟩, ⟨_, hm2, _, hk2⟩⟩, ⟨_, hm3, hk3⟩⟩, ⟨_, hm4, hP4, hk4⟩⟩, ⟨hR5, hm5, _, hk5⟩⟩ _ => ?_) le_rfl⟩
    obtain ⟨_, _, hR0, hH0, hD0, _, hE0, hm_hdr, hpre0, hbits0, hinv0⟩ := hI0
    have hregs : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS →
        (execs stepS8Code (execs dstepCode (execs wrCode (execs mask8Code (execs rdCode c))))).data.regs i = c.data.regs i :=
      fun i hi hnp hns => by rw [hk5 i hi hns, hk4 i hi hnp, hk3 i hi, hk2 i hi, hk1 i hi]
    have hmem_eq : (execs stepS8Code (execs dstepCode (execs wrCode (execs mask8Code (execs rdCode c))))).data.mem = memW w m (h + 1) P (gv &&& 255) := by rw [hm5, hm4, hm3, hm2, hm1]
    have hinv_m : m (h + 1 + P / w) < 2 ^ (P % w) := hm0_eq ▸ hinv0
    refine ⟨by omega, hblob_len, by rwa [show S + 8 = S0 + 8 * (N - k) by omega] at hR5,
      (hregs regHp (by decide) (by decide) (by decide)).trans hH0,
      (hregs xD (by decide) (by decide) (by decide)).trans hD0,
      by rw [hk5 xP (by decide) (by decide), hP4]; omega,
      (hregs xE (by decide) (by decide) (by decide)).trans hE0,
      by rw [hmem_eq, memW_lt m (by omega), ← hm0_eq]; exact hm_hdr,
      fun x hx => by rw [hmem_eq, memW_lt m (by omega), ← hm0_eq]; exact hpre0 x hx, ?_, ?_⟩
    · intro t ht; rw [hmem_eq]
      by_cases htt : t < P
      · rw [sb_memW_lt hw0 m (h + 1) P _ t htt, ← hm0_eq]; exact hbits0 t htt
      · obtain ⟨r, rfl⟩ : ∃ r, t = P + r := ⟨t - P, by omega⟩
        rw [sb_memW_field hw0 m (h + 1) P _ r (by omega) hinv_m,
          show (255 : Nat) = 2 ^ 8 - 1 by norm_num, and_two_pow_sub_one, Nat.testBit_mod_two_pow]
        simp only [show r < 8 by omega, decide_true, Bool.true_and]
        rw [rdVal_sb hw0 m a S 9 r (by omega) (by omega), ← hm0_eq, readSt_sb hw0 hR0 (by omega),
          getElem_idx_eq bs_all (by omega : S + r = S0 + (P + r)), ← hblob_eq (P + r) (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [hmem_eq, show 8 * (N - k) = P + 8 by omega]
      exact memW_inv hw0 m (h + 1) P (gv &&& 255) 8 (by omega) (lt_of_le_of_lt Nat.and_le_right (by norm_num)) hinv_m
  obtain ⟨gL, hgL⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.eq xP xE)
    (ReadRawInv w dst fp hp0 a h S0 N m0 m_pre q0 bs_all blob_bs) (fun _ => 40) hbr hj
    (fun k c pc' hI => ⟨hI.1, hI.2.1, readSt_goto pc' hI.2.2.1, hI.2.2.2⟩)
    (fun _ _ ⟨_, _, _, _, _, hP, hE, _⟩ => by simp [condHolds, hP, hE])
    (fun _ _ _ ⟨hk, _, _, _, _, hP, hE, _⟩ => by simp [condHolds, hP, hE]; omega) hB N
  exact ⟨gL, hgL.mono' (fun _ h => h) (fun _ _ _ h => h) (by rw [loopTimeVar_const])⟩

set_option linter.unusedSimpArgs false in
private theorem readRawBlob_det (shift o dst : Nat) (hb : BlockAt p o (readRawBlobCode shift o))
    (fp hp0 a h S0 N : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all blob_bs : List Bool)
    (hw : 16 ≤ w) (hshift : shift ≤ 8) (h8N : 1 <<< shift = 8 * N) (hN_pos : 0 < N)
    (hblob_len : blob_bs.length = 8 * N) (hS_end : S0 + 8 * N ≤ bs_all.length)
    (hblob_eq : ∀ t (ht : t < 8 * N), blob_bs[t]'(by omega) = bs_all[S0 + t]'(by omega))
    (hfL : Fits w bs_all.length) (hfh : Fits w (h + 1 + wordsFor w (8 * N) + 1)) :
    ∃ g, DetB (spec := spec) w M p o 56
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp = h) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 8 * N) c' ∧
        c'.data.regs regHp = h + 1 + wordsFor w (8 * N) ∧ c'.data.regs xF = h ∧
        BlobAt w c'.data.mem (hp0 + 30) (c'.data.regs regHp) h blob_bs ∧
        AgreeOn 0 h c.data.mem c'.data.mem) (N * 42 + 15) := by
  have hw0 : 0 < w := by omega
  let pre : List (RAMInstr numRegs) :=
    [.const u4 1, .const u5 shift, .bin .shiftLeft xE u4 u5, .store regHp xE,
     .bin .add xD regHp u4, .const xP 0, .store xD xP]
  let post : List (RAMInstr numRegs) :=
    [.copy xF regHp, .const u4 1, .bin .sub u3 xE u4, .bin .div u3 u3 xW,
     .const u4 2, .bin .add regHp regHp u4, .bin .add regHp regHp u3]
  refine det_param _ (fun c => c.data.mem)
    (fun m_pre c => (ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp = h) ∧ c.data.mem = m_pre) _
    (fun c hc => ⟨hc, rfl⟩) (fun m_pre => ?_)
  have hf8N : Fits w (8 * N) := by rw [← h8N, Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hdiv_le : (8 * N) / w ≤ wordsFor w (8 * N) := div_le_wordsFor hw0
  have hwf_eq : 2 + (8 * N - 1) / w = 1 + wordsFor w (8 * N) := by rw [wordsFor_eq hw0 (by omega)]; omega
  have hPre : DetB (spec := spec) w M p o 7
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp = h ∧ c.data.mem = m_pre)
      (execs pre) (fun _ c' => ReadRawInv w dst fp hp0 a h S0 N m0 m_pre q0 bs_all blob_bs N c') 7 :=
    (det_rd_alloc (spec := spec) (M := M) (P := fun c => c.data.regs regHp = h ∧ c.data.mem = m_pre)
      (Q := fun _ c' => c'.data.regs regHp = h ∧ c'.data.regs xD = h + 1 ∧ c'.data.regs xP = 0 ∧
        c'.data.regs xE = 8 * N ∧ c'.data.mem = Function.update (Function.update m_pre h (8 * N)) (h + 1) 0)
      pre 7 hb.left.left w dst fp hp0 a S0 m0 q0 bs_all
      (fun c _ ⟨hH, _⟩ => by
        gsafe [pre, hH, h8N]
        exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by omega), hf8N,
          fits_mono hfh (by omega), fits_two_pow_le hw (by norm_num)⟩)
      (fun c _ ⟨hH, _⟩ => by gsimp [pre, hH]; omega)
      (fun c hR ⟨hH, hm⟩ x hx => by
        have hm' : (execs pre c).data.mem = Function.update (Function.update m_pre h (8 * N)) (h + 1) 0 := by
          gsimp [pre, hH, hm, h8N]
        have := hR.hp; rw [hm', hm]; upd_ne)
      (fun c _ ⟨hH, hm⟩ => ⟨by gsimp [pre, hH], by gsimp [pre, hH], by gsimp [pre],
        by gsimp [pre, h8N], by gsimp [pre, hH, hm, h8N]⟩)).mono'
      (fun _ h => h) (fun _ _ _ ⟨hR, hH, hD, hP, hE, hm⟩ =>
        ⟨le_rfl, hblob_len, by simpa [Nat.sub_self] using hR, hH, hD, by simpa using hP, hE,
         by rw [hm]; upd_ne, fun x hx => by rw [hm]; upd_ne, fun _ ht => by simp at ht,
         by simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_div, Nat.zero_mod, Nat.add_zero, Nat.pow_zero]
            rw [hm]; upd_ne; omega⟩) le_rfl
  obtain ⟨gL, hgL⟩ := readRawSegLoop_det (spec := spec) (M := M) (o + 7) dst (by simpa [readRawBlobCode, pre] using hb.left.right)
    fp hp0 a h S0 N m0 m_pre q0 bs_all blob_bs hw hblob_len hS_end hblob_eq hfL hf8N
    (fits_mono hfh (by generalize (8 * N) / w = q at hdiv_le ⊢; omega))
  have hPost : DetB (spec := spec) w M p (o + 49) 7
      (ReadRawInv w dst fp hp0 a h S0 N m0 m_pre q0 bs_all blob_bs 0) (execs post)
      (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 8 * N) c' ∧
        c'.data.regs regHp = h + 1 + wordsFor w (8 * N) ∧ c'.data.regs xF = h ∧
        BlobAt w c'.data.mem (hp0 + 30) (c'.data.regs regHp) h blob_bs ∧ AgreeOn 0 h m_pre c'.data.mem) 7 :=
    (det_rd_alloc (spec := spec) (M := M)
      (P := fun c => ReadRawInv w dst fp hp0 a h S0 N m0 m_pre q0 bs_all blob_bs 0 c)
      (Q := fun _ c' => c'.data.regs regHp = h + 1 + wordsFor w (8 * N) ∧ c'.data.regs xF = h ∧
        BlobAt w c'.data.mem (hp0 + 30) (c'.data.regs regHp) h blob_bs ∧ AgreeOn 0 h m_pre c'.data.mem)
      post 7 (by simpa [readRawBlobCode, pre, post, Nat.add_assoc] using hb.right)
      w dst fp hp0 a (S0 + 8 * N) m0 q0 bs_all
      (fun c hR ⟨_, _, _, hH, _, _, hE, _⟩ => by
        gsafe [post, hH, hE, hR.xw]
        exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hf8N (by omega),
          fits_mono hf8N (le_trans (Nat.div_le_self _ _) (by omega)), fits_two_pow_le hw (by norm_num),
          fits_mono hfh (by omega), fits_mono hfh (by generalize (8 * N - 1) / w = q at hwf_eq ⊢; omega)⟩)
      (fun c hR ⟨_, _, _, hH, _, _, hE, _⟩ => by gsimp [post, hH, hE, hR.xw]; omega)
      (fun _ _ _ _ _ => rfl)
      (fun c hR ⟨_, _, _, hH, _, _, hE, hm_hdr, hpre0, hbits0, _⟩ =>
        have hH' : (execs post c).data.regs regHp = h + 1 + wordsFor w (8 * N) := by
          gsimp [post, hH, hE, hR.xw]; generalize (8 * N - 1) / w = q at hwf_eq ⊢; omega
        have hm' : (execs post c).data.mem = c.data.mem := rfl
        have hunp : unpackWords w c.data.mem (h + 1) blob_bs.length = blob_bs :=
          (unpackWords_eq_iff_sb hw0 c.data.mem (h + 1) blob_bs).mpr fun t ht => by
            rw [hbits0 t (by simpa [Nat.sub_zero, hblob_len] using ht),
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
        ⟨hH', by gsimp [post, hH], by
          rw [hH', hm']; exact ⟨by rw [hm_hdr, hblob_len], hH ▸ hR.hp, by rw [hblob_len], hunp⟩,
          fun x _ hx => hm' ▸ hpre0 x hx⟩)).mono'
      (fun _ hI => ⟨by simpa [Nat.sub_zero] using hI.2.2.1, hI⟩) (fun _ _ _ h => h) le_rfl
  exact ⟨_, (det_chain_le (det_chain (det_pre hPre (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)) hgL (ltot := 49))
    hPost (ltot := 56) (ttot := N * 42 + 15)).mono' (fun _ h => h)
    (fun _ _ ⟨_, hm⟩ ⟨hR', hH', hxF', hbl, hag⟩ _ => ⟨hR', hH', hxF', hbl, hm ▸ hag⟩) le_rfl⟩

/-- Read a raw `2^shift`-bit blob and store its pointer in spine slot `hp0 + slot` (`64` instrs). -/
@[expose] def readRawToSpineCode (shift dst slot o : Nat) : List (RAMInstr numRegs) :=
  readRawBlobCode shift o ++ storeHp0OffCode dst xF slot

@[simp] theorem readRawToSpineCode_length (shift dst slot o : Nat) : (readRawToSpineCode shift dst slot o).length = 64 := rfl

end ReadCore

/-! ## 4. `skipBytesTailCode`, `readSeedKeyCode`, and `readBytesBlobCode` -/

section ReadSeedAndBytes

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

@[expose] def skipTagCheckCode : List (RAMInstr numRegs) :=
  rdCode ++ [.const u4 1, .bin .and u3 u3 u4, .const u4 0]

@[expose] def skipBytesBodyCode : List (RAMInstr numRegs) :=
  [.const u5 9, .bin .add xS xS u5] ++ skipTagCheckCode

@[expose] def skipBytesScanLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oL + 26) :: skipBytesBodyCode ++ [.jump oL]

/-- Scan `m` `true`-framed 9-bit byte cells starting at `S0`, stopping AT the terminating `false`
bit (`S0 + 9 * m`) without consuming it (`48` instructions). -/
@[expose] def scanBytesCode (o : Nat) : List (RAMInstr numRegs) :=
  skipTagCheckCode ++ skipBytesScanLoop (o + 22)

/-- Scan `m` `true`-framed 9-bit byte cells AND consume the terminating `false` bit (`50` instrs). -/
@[expose] def skipBytesTailCode (o : Nat) : List (RAMInstr numRegs) :=
  scanBytesCode o ++ [.const u5 1, .bin .add xS xS u5]

@[simp] theorem skipTagCheckCode_length : skipTagCheckCode.length = 22 := rfl
@[simp] theorem skipBytesBodyCode_length : skipBytesBodyCode.length = 24 := rfl
@[simp] theorem skipBytesScanLoop_length (oL : Nat) : (skipBytesScanLoop oL).length = 26 := rfl
@[simp] theorem scanBytesCode_length (o : Nat) : (scanBytesCode o).length = 48 := rfl
@[simp] theorem skipBytesTailCode_length (o : Nat) : (skipBytesTailCode o).length = 50 := rfl

@[expose] def ScanBytesInv (w dst fp hp0 a S0 m : Nat) (m0 m_init : Nat → Nat)
    (rs : Fin numRegs → Nat) (q0 : Nat) (bs_all : List Bool) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ m ∧ ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 9 * (m - k)) c ∧
  c.data.mem = m_init ∧ c.data.regs u3 = (if k = 0 then 0 else 1) ∧ c.data.regs u4 = 0 ∧
  ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c.data.regs i = rs i

private theorem skipTagCheck_det (o dst : Nat) (hb : BlockAt p o skipTagCheckCode)
    (fp hp0 a S : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hw : 16 ≤ w) (hS_lt : S < bs_all.length) (hfL : Fits w bs_all.length) (hfh0 : Fits w hp0) :
    ∃ g, DetB (spec := spec) w M p o 22 (ReadSt w dst fp hp0 a m0 q0 bs_all S) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = (if bs_all[S]'hS_lt then 1 else 0) ∧ c'.data.regs u4 = 0 ∧ Keep c c') 22 := by
  refine det_param _ (fun c => c.data.mem)
    (fun m c => ReadSt w dst fp hp0 a m0 q0 bs_all S c ∧ c.data.mem = m) _ (fun c hc => ⟨hc, rfl⟩) (fun m => ?_)
  by_cases ha_ok : a + wordsFor w bs_all.length ≤ hp0
  swap; · exact det_vac_of fun _ hc => ha_ok hc.1.ahp
  let gv := rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9
  have hR := rd_readSt_det (spec := spec) (M := M) o dst hb.left fp hp0 a S m0 m q0 bs_all hw ha_ok hS_lt hfL hfh0
  have hT := det_rd_noS (spec := spec) (M := M) (P := fun c => c.data.regs u3 = gv)
    (Q := fun c c' => c'.data.regs u3 = (gv &&& 1) ∧ c'.data.regs u4 = 0 ∧ Keep c c')
    [.const u4 1, .bin .and u3 u3 u4, .const u4 0] 3 (by simpa [skipTagCheckCode] using hb.right)
    w dst fp hp0 a S S m0 q0 bs_all
    (fun _ _ hu3 => by
      gsafe [hu3]
      exact ⟨fits_two_pow_le hw (by norm_num), lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num)),
        fits_two_pow_le hw (by norm_num)⟩)
    (fun c hR _ => by gsimp [hR.s])
    (fun c _ hu3 => ⟨by gsimp [hu3], by gsimp [], fun i hi => by
      have h13 : i ≠ u3 := fun h => by subst h; simp at hi
      have h14 : i ≠ u4 := fun h => by subst h; simp at hi
      gsimp [h13, h14]⟩)
  exact ⟨_, (DetB.len_eq (len' := 22) (det_seq hR hT (fun _ _ _ h => ⟨h.1, h.2.2.2⟩)) rfl).mono' (fun _ h => h)
    (fun _ _ ⟨hR0, hm⟩ ⟨⟨_, hm1, hk1, _⟩, ⟨hR2, hm2, _, hu3, hu4, hk2⟩⟩ _ =>
      have hbit : gv &&& 1 = (if bs_all[S]'hS_lt then 1 else 0) := by
        rw [and_one_of_testBit, rdVal_sb (by omega) m a S 9 0 (by omega) (by omega), Nat.add_zero, ← hm, readSt_sb (by omega) hR0 hS_lt]
      ⟨hR2, by rw [hm2, hm1, hm], hu3.trans hbit, hu4, fun i hi => (hk2 i hi).trans (hk1 i hi)⟩) le_rfl⟩

theorem scanBytes_det (o dst : Nat) (hb : BlockAt p o (scanBytesCode o))
    (fp hp0 a S0 m : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hw : 16 ≤ w) (hS_end : S0 + 9 * m + 1 ≤ bs_all.length)
    (htags : ∀ j (hj : j < m), bs_all[S0 + 9 * j]'(by omega) = true)
    (hterm : bs_all[S0 + 9 * m]'(by omega) = false)
    (hfL : Fits w bs_all.length) (hfh0 : Fits w hp0) :
    ∃ g, DetB (spec := spec) w M p o 48 (ReadSt w dst fp hp0 a m0 q0 bs_all S0) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 9 * m) c' ∧ c'.data.mem = c.data.mem ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c'.data.regs i = c.data.regs i) (26 * m + 23) := by
  refine det_param _ (fun c => (c.data.mem, c.data.regs))
    (fun mr c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.mem = mr.1 ∧ c.data.regs = mr.2) _
    (fun c hc => ⟨hc, rfl, rfl⟩) (fun ⟨m_init, rs⟩ => ?_)
  obtain ⟨gI, hgI⟩ := skipTagCheck_det (spec := spec) (M := M) o dst hb.left fp hp0 a S0 m0 q0 bs_all hw (by omega) hfL hfh0
  have hInit : DetB (spec := spec) w M p o 22
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.mem = m_init ∧ c.data.regs = rs) gI
      (fun _ c' => ScanBytesInv w dst fp hp0 a S0 m m0 m_init rs q0 bs_all m c') 22 :=
    hgI.mono' (fun _ h => h.1) (fun _ _ ⟨_, hm, hrs⟩ ⟨hR', hm', hu3, hu4, hk⟩ =>
      ⟨le_rfl, by simpa [Nat.sub_self] using hR', hm'.trans hm, by
        rcases Nat.eq_zero_or_pos m with rfl | hp
        · simp only [ite_true]; rw [hu3]; simpa using hterm
        · simp only [show m ≠ 0 by omega, ite_false]; rw [hu3]; simpa using htags 0 hp,
       hu4, fun i hi _ => (hk i hi).trans (congrFun hrs i)⟩) le_rfl
  let oL := o + 22
  obtain ⟨hbr, hj, hbody⟩ := blockAt_while_parts (lb := 24) (by simpa [scanBytesCode, skipBytesScanLoop, Nat.add_assoc] using hb.right) rfl
  have hB : ∀ k, ∃ gB, DetB (spec := spec) w M p (oL + 1) 24
      (ScanBytesInv w dst fp hp0 a S0 m m0 m_init rs q0 bs_all (k + 1)) gB
      (fun _ c' => ScanBytesInv w dst fp hp0 a S0 m m0 m_init rs q0 bs_all k c') 24 := by
    intro k; by_cases hk : k + 1 ≤ m
    swap; · exact det_vac_of fun _ hc => hk hc.1
    set j := m - (k + 1); set S := S0 + 9 * j
    have hStep := det_rd_noS (spec := spec) (M := M)
      (P := fun c => c.data.mem = m_init ∧ ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c.data.regs i = rs i)
      (Q := fun _ c' => c'.data.mem = m_init ∧ ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c'.data.regs i = rs i)
      [.const u5 9, .bin .add xS xS u5] 2 hbody.left w dst fp hp0 a S (S + 9) m0 q0 bs_all
      (fun c hR _ => by gsafe [hR.s]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfL (by omega)⟩)
      (fun c hR _ => by gsimp [hR.s])
      (fun c _ ⟨hm, hrs⟩ => ⟨hm, fun i hi hns => by
        have h15 : i ≠ u5 := fun h => by subst h; simp at hi
        gsimp [hns, h15]; exact hrs i hi hns⟩)
    obtain ⟨gC, hgC⟩ := skipTagCheck_det (spec := spec) (M := M) (oL + 3) dst
      (by simpa [skipBytesBodyCode, Nat.add_assoc] using hbody.right) fp hp0 a (S + 9) m0 q0 bs_all hw (by omega) hfL hfh0
    exact ⟨_, (DetB.len_eq (len' := 24) (det_seq (det_pre hStep fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.2.2⟩) hgC
      (fun _ _ _ h => h.1)) rfl).mono' (fun _ h => h) (fun _ _ _ ⟨⟨_, _, _, hm1, hrs1⟩, ⟨hR2, hm2, hu3, hu4, hk2⟩⟩ =>
      ⟨by omega, by rwa [show S + 9 = S0 + 9 * (m - k) by omega] at hR2, hm2.trans hm1, by
        rcases Nat.eq_zero_or_pos k with rfl | hp
        · simp only [ite_true]; rw [hu3]; simp [show S + 9 = S0 + 9 * m by omega, hterm]
        · simp only [show k ≠ 0 by omega, ite_false]; rw [hu3]; simp [show S + 9 = S0 + 9 * (j + 1) by omega, htags (j + 1) (by omega)],
       hu4, fun i hi hns => (hk2 i hi).trans (hrs1 i hi hns)⟩) le_rfl⟩
  obtain ⟨gL, hgL⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.eq u3 u4)
    (ScanBytesInv w dst fp hp0 a S0 m m0 m_init rs q0 bs_all) (fun _ => 24) hbr hj
    (fun _ _ pc' hI => ⟨hI.1, readSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ _ ⟨_, _, _, hu3, hu4, _⟩ => by simp [condHolds, hu3, hu4])
    (fun _ _ _ ⟨_, _, _, hu3, hu4, _⟩ => by simp [condHolds, hu3, hu4]) hB m
  exact ⟨_, (det_chain_le hInit hgL (ltot := 48) (ttot := 26 * m + 23) (ht := by rw [loopTimeVar_const]; omega)).mono'
    (fun _ h => h) (fun _ _ ⟨_, hm0, hrs0⟩ ⟨_, hR', hm', _, _, hrs'⟩ _ =>
      ⟨by simpa [Nat.sub_zero] using hR', hm'.trans hm0.symm, fun i hi hns => (hrs' i hi hns).trans (congrFun hrs0.symm i)⟩) le_rfl⟩

theorem skipBytesTail_det (o dst : Nat) (hb : BlockAt p o (skipBytesTailCode o))
    (fp hp0 a S0 m : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hw : 16 ≤ w) (hS_end : S0 + 9 * m + 1 ≤ bs_all.length)
    (htags : ∀ j (hj : j < m), bs_all[S0 + 9 * j]'(by omega) = true)
    (hterm : bs_all[S0 + 9 * m]'(by omega) = false)
    (hfL : Fits w bs_all.length) (hfh0 : Fits w hp0) :
    ∃ g, DetB (spec := spec) w M p o 50 (ReadSt w dst fp hp0 a m0 q0 bs_all S0) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 9 * m + 1) c' ∧ c'.data.mem = c.data.mem ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c'.data.regs i = c.data.regs i) (26 * m + 25) := by
  obtain ⟨gS, hgS⟩ := scanBytes_det (spec := spec) (M := M) o dst hb.left fp hp0 a S0 m m0 q0 bs_all hw hS_end htags hterm hfL hfh0
  have hPost := det_rd_noS (spec := spec) (M := M) (P := fun _ => True)
    (Q := fun c c' => ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c'.data.regs i = c.data.regs i)
    [.const u5 1, .bin .add xS xS u5] 2 (by simpa [skipBytesTailCode] using hb.right)
    w dst fp hp0 a (S0 + 9 * m) (S0 + 9 * m + 1) m0 q0 bs_all
    (fun c hR _ => by gsafe [hR.s]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfL (by omega)⟩)
    (fun c hR _ => by gsimp [hR.s])
    (fun _ _ _ i hi hns => by
      have h15 : i ≠ u5 := fun h => by subst h; simp at hi
      gsimp [hns, h15])
  exact ⟨_, (DetB.len_eq (len' := 50) (det_seq hgS hPost (fun _ _ _ h => ⟨h.1, trivial⟩)) rfl).mono' (fun _ h => h)
    (fun _ _ _ ⟨⟨_, hm1, hk1⟩, ⟨hR2, hm2, _, hk2⟩⟩ =>
      ⟨hR2, hm2.trans hm1, fun i hi hns => (hk2 i hi hns).trans (hk1 i hi hns)⟩) (by omega)⟩

/-! ### `readSeedKeyCode`: unframes `mk.seed` (`HKDF.bytesToKey32`) into a fresh `BV256` blob -/

@[expose] def readSeedKeyCode (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 1, .const u5 8, .bin .shiftLeft xE u4 u5, .store regHp xE,
   .bin .add xD regHp u4, .const xP 0, .store xD xP] ++
  deconvLoop (o + 7) ++ skipBytesTailCode (o + 51) ++
  [.copy xF regHp, .const u4 1, .const u5 8, .bin .shiftLeft u3 u4 u5,
   .bin .sub u3 u3 u4, .bin .div u3 u3 xW, .const u4 2,
   .bin .add regHp regHp u4, .bin .add regHp regHp u3]

@[simp] theorem readSeedKeyCode_length (o : Nat) : (readSeedKeyCode o).length = 110 := rfl

@[expose] def SeedDeconvInv (w dst fp hp0 a h S0 K : Nat) (seed : List (BitVec 8))
    (m0 m_pre : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ 32 ∧ seed.length = K ∧
  ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 9 * min (32 - k) K) c ∧
  c.data.regs regHp = h ∧ c.data.regs xD = h + 1 ∧ c.data.regs xP = 8 * (32 - k) ∧
  c.data.regs xE = 256 ∧ c.data.mem h = 256 ∧
  (∀ x, x < h → c.data.mem x = m_pre x) ∧
  (∀ t, t < 8 * (32 - k) → sb w c.data.mem (h + 1) t = dB seed t) ∧
  c.data.mem (h + 1 + 8 * (32 - k) / w) < 2 ^ (8 * (32 - k) % w)

private theorem encode_bytes_len (bs : List (BitVec 8)) : (BitCodec.encode bs).length = 9 * bs.length + 1 := by
  rw [encode_bytes_dB, frameF_length]

private theorem encode_bytes_tag (bs : List (BitVec 8)) (j : Nat) (hj : j < bs.length) :
    (BitCodec.encode bs)[9 * j]'(by rw [encode_bytes_len]; omega) = true := by
  have heq : (BitCodec.encode bs)[9 * j]'(by rw [encode_bytes_len]; omega) =
      (frameF bs.length (dB bs))[9 * j]'(by rw [frameF_length]; omega) := by simp only [encode_bytes_dB]
  rw [heq, frameF_getElem]; simp [show 9 * j ≠ 9 * bs.length by omega]

private theorem encode_bytes_term (bs : List (BitVec 8)) :
    (BitCodec.encode bs)[9 * bs.length]'(by rw [encode_bytes_len]; omega) = false := by
  have heq : (BitCodec.encode bs)[9 * bs.length]'(by rw [encode_bytes_len]; omega) =
      (frameF bs.length (dB bs))[9 * bs.length]'(by rw [frameF_length]; omega) := by simp only [encode_bytes_dB]
  rw [heq, frameF_getElem]; simp

private theorem encode_bytes_bit (bs : List (BitVec 8)) (j r : Nat) (hj : j < bs.length) (hr : r < 8) :
    (BitCodec.encode bs)[9 * j + 1 + r]'(by rw [encode_bytes_len]; omega) = dB bs (8 * j + r) := by
  have heq : (BitCodec.encode bs)[9 * j + 1 + r]'(by rw [encode_bytes_len]; omega) =
      (frameF bs.length (dB bs))[9 * j + 1 + r]'(by rw [frameF_length]; omega) := by simp only [encode_bytes_dB]
  rw [heq, frameF_getElem]
  simp only [show 9 * j + 1 + r ≠ 9 * bs.length by omega, ite_false, show (9 * j + 1 + r) % 9 = r + 1 by omega,
    show (9 * j + 1 + r) / 9 = j by omega, show r + 1 ≠ 0 by omega]; congr 1

private theorem seedDeconvLoop_det (oL dst : Nat) (hb : BlockAt p oL (deconvLoop oL))
    (fp hp0 a h S0 K : Nat) (seed : List (BitVec 8)) (m0 m_pre : Nat → Nat) (q0 : Nat)
    (bs_all : List Bool) (hw : 16 ≤ w) (hK : seed.length = K) (hS_end : S0 + 9 * K + 10 ≤ bs_all.length)
    (hseed_eq : ∀ t (ht : t < 9 * K + 1),
      bs_all[S0 + t]'(by omega) = (BitCodec.encode seed)[t]'(by rw [encode_bytes_len, hK]; exact ht))
    (hfL : Fits w bs_all.length) (hfh : Fits w (h + 1 + 256 / w + 1)) :
    ∃ g, DetB (spec := spec) w M p oL 44
      (SeedDeconvInv w dst fp hp0 a h S0 K seed m0 m_pre q0 bs_all 32) g
      (fun _ c' => SeedDeconvInv w dst fp hp0 a h S0 K seed m0 m_pre q0 bs_all 0 c') (32 * 44 + 1) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hbr, hj, hbody⟩ := blockAt_while_parts (lb := 42) hb rfl
  have hB : ∀ k, ∃ gB, DetB (spec := spec) w M p (oL + 1) 42
      (SeedDeconvInv w dst fp hp0 a h S0 K seed m0 m_pre q0 bs_all (k + 1)) gB
      (fun _ c' => SeedDeconvInv w dst fp hp0 a h S0 K seed m0 m_pre q0 bs_all k c') 42 := by
    intro k; by_cases hk : k + 1 ≤ 32
    swap; · exact det_vac_of fun _ hc => hk hc.1
    refine det_param _ (fun c => c.data.mem)
      (fun m c => SeedDeconvInv w dst fp hp0 a h S0 K seed m0 m_pre q0 bs_all (k + 1) c ∧ c.data.mem = m) _
      (fun c hc => ⟨hc, rfl⟩) (fun m => ?_)
    by_cases ha_ok : a + wordsFor w bs_all.length ≤ hp0 ∧ hp0 + 30 ≤ h
    swap; · exact det_vac_of fun _ ⟨hc, _⟩ => ha_ok ⟨hc.2.2.1.ahp, hc.2.2.2.1 ▸ hc.2.2.1.hp⟩
    set j := 32 - (k + 1); set S := S0 + 9 * min j K; set P := 8 * j
    set gv := rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9; set gv' := (gv >>> 1) * (gv &&& 1)
    have hf256 : Fits w 256 := fits_two_pow_le hw (by norm_num)
    have hle_div := Nat.div_le_div_right (c := w) (show P ≤ 256 by omega)
    have hg'8 : gv' < 2 ^ 8 := by
      have hf1 : gv &&& 1 ≤ 1 := Nat.and_le_right
      have hsh : gv >>> 1 < 2 ^ 8 := by rw [Nat.shiftRight_eq_div_pow]; have := rdVal_lt (w := w) (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9 (by omega); omega
      exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ hf1) (Nat.mul_one _).le) hsh
    have h1 := (rd_readSt_det (spec := spec) (M := M) (oL + 1) dst hbody.left.left.left fp hp0 a S m0 m q0 bs_all
      hw ha_ok.1 (by omega) hfL (fits_mono hfh (by have := ha_ok.2; generalize 256 / w = q; omega))).mono'
      (Pre' := fun c => SeedDeconvInv w dst fp hp0 a h S0 K seed m0 m_pre q0 bs_all (k + 1) c ∧ c.data.mem = m)
      (Q' := fun c c' => (ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧ c'.data.mem = m ∧ Keep c c' ∧
        c'.data.regs u3 = gv) ∧ SeedDeconvInv w dst fp hp0 a h S0 K seed m0 m_pre q0 bs_all (k + 1) c ∧ c.data.mem = m)
      (fun _ ⟨hI, hm⟩ => ⟨hI.2.2.1, hm⟩) (fun _ _ h hq => ⟨hq, h⟩) le_rfl
    have h2 := dfix_det (spec := spec) (M := M) (oL + 20) (by simpa using hbody.left.left.right) gv S hw
      (rdVal_lt _ _ _ 9 (by omega)) (fits_mono hfL (by omega))
    have h3 := wr_det (spec := spec) (M := M) (oL + 27) (by simpa [Nat.add_assoc] using hbody.left.right) (h + 1) P gv' hw
      (lt_of_lt_of_le hg'8 (by norm_num))
      (fits_mono hfh (by generalize 256 / w = q2 at hfh hle_div; generalize P / w = q1 at hle_div ⊢; omega))
      (fits_mono hf256 (by omega))
    have h4 := dstep_det (spec := spec) (M := M) (oL + 41) (by simpa [dbodyCode, Nat.add_assoc] using hbody.right) P hw (fits_mono hf256 (by omega))
    have h12 := det_seq h1 h2 (fun _ _ _ ⟨⟨hR1, _, _, hu3⟩, _⟩ => ⟨hu3, hR1.s⟩)
    have h123 := det_seq (DetB.len_eq (len' := 26) h12 rfl) h3 (fun _ _ _ ⟨⟨⟨hR1, hm1, hk1, _⟩, hI, hm⟩, ⟨_, hm2, _, hu3, hk2⟩⟩ =>
      ⟨by rw [hk2 xW (by decide) (by decide)]; exact hR1.xw, by rw [hk2 xD (by decide) (by decide), hk1 xD (by decide)]; exact hI.2.2.2.2.1,
       by rw [hk2 xP (by decide) (by decide), hk1 xP (by decide)]; exact hI.2.2.2.2.2.1, hu3,
       by rw [hm2, hm1, ← hm]; exact hI.2.2.2.2.2.2.2.2.2.2⟩)
    have hAll := DetB.len_eq (len' := 42) (det_seq (DetB.len_eq (len' := 40) h123 rfl) h4 (fun _ _ _
      ⟨⟨⟨⟨_, _, hk1, _⟩, hI, _⟩, ⟨_, _, _, _, hk2⟩⟩, ⟨_, _, hk3⟩⟩ => by
      rw [hk3 xP (by decide), hk2 xP (by decide) (by decide), hk1 xP (by decide)]; exact hI.2.2.2.2.2.1)) rfl
    refine ⟨_, hAll.mono' (fun _ h => h) (fun c _ ⟨hI0, hm0_eq⟩
      ⟨⟨⟨⟨⟨hR1, hm1, hk1, _⟩, _, _⟩, ⟨hq2, hm2, hS2, _, hk2⟩⟩, ⟨hq3, hm3, hk3⟩⟩, ⟨hq4, hm4, hP4, hk4⟩⟩ _ => ?_) le_rfl⟩
    obtain ⟨_, _, hR0, hH0, hD0, _, hE0, hm_hdr, hpre0, hbits0, hinv0⟩ := hI0
    have hregs : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS →
        (execs dstepCode (execs wrCode (execs dfixCode (execs rdCode c)))).data.regs i = c.data.regs i :=
      fun i hi hnp hns => by rw [hk4 i hi hnp, hk3 i hi, hk2 i hi hns, hk1 i hi]
    have hmem_eq : (execs dstepCode (execs wrCode (execs dfixCode (execs rdCode c)))).data.mem = memW w m (h + 1) P gv' := by rw [hm4, hm3, hm2, hm1]
    have hinv_m : m (h + 1 + P / w) < 2 ^ (P % w) := hm0_eq ▸ hinv0
    have hstep : S + (gv &&& 1) * 9 = S0 + 9 * min (32 - k) K ∧ ∀ r < 8, gv'.testBit r = dB seed (P + r) := by
      have htb0 : gv.testBit 0 = sb w m a S := rdVal_sb hw0 m a S 9 0 (by omega) (by omega)
      rcases Nat.lt_or_ge j K with hjK | hjK
      · have hmj : min j K = j := Nat.min_eq_left (le_of_lt hjK)
        have htag : sb w m a S = true := by
          rw [← hm0_eq, readSt_sb hw0 hR0 (by omega), getElem_idx_eq bs_all (show S = S0 + 9 * j by simp [S, hmj]), hseed_eq (9 * j) (by omega)]
          exact encode_bytes_tag seed j (by omega)
        have hf1 : gv &&& 1 = 1 := by rw [and_one_of_testBit, htb0, htag]; rfl
        refine ⟨by rw [hf1, show min (32 - k) K = j + 1 by omega]; simp [S, hmj]; omega, fun r hr => ?_⟩
        rw [show gv' = gv >>> 1 by simp [gv', hf1], Nat.testBit_shiftRight, rdVal_sb hw0 m a S 9 (1 + r) (by omega) (by omega),
          ← hm0_eq, readSt_sb hw0 hR0 (by omega), getElem_idx_eq bs_all (show S + (1 + r) = S0 + (9 * j + 1 + r) by simp [S, hmj]; omega),
          hseed_eq (9 * j + 1 + r) (by omega)]; exact encode_bytes_bit seed j r (by omega) hr
      · have hmj : min j K = K := Nat.min_eq_right hjK
        have htag : sb w m a S = false := by
          rw [← hm0_eq, readSt_sb hw0 hR0 (by omega), getElem_idx_eq bs_all (show S = S0 + 9 * K by simp [S, hmj]), hseed_eq (9 * K) (by omega)]
          subst hK; exact encode_bytes_term seed
        have hf0 : gv &&& 1 = 0 := by rw [and_one_of_testBit, htb0, htag]; rfl
        refine ⟨by rw [hf0, show min (32 - k) K = K by omega]; simp [S, hmj], fun r hr => ?_⟩
        rw [show gv' = 0 by simp [gv', hf0], Nat.zero_testBit, Templates.DeconvLoop.dB_of_ge seed (P + r) (by omega)]
    refine ⟨by omega, hK, readSt_frame hR1 (by rw [hq4, hq3, hq2])
        (by rw [hk4 regFp (by decide) (by decide), hk3 regFp (by decide), hk2 regFp (by decide) (by decide)])
        (by rw [hk4 regHp (by decide) (by decide), hk3 regHp (by decide), hk2 regHp (by decide) (by decide)])
        (by rw [hk4 xW (by decide) (by decide), hk3 xW (by decide), hk2 xW (by decide) (by decide)])
        (by rw [hk4 xMask (by decide) (by decide), hk3 xMask (by decide), hk2 xMask (by decide) (by decide)])
        (by rw [hk4 xB (by decide) (by decide), hk3 xB (by decide), hk2 xB (by decide) (by decide)])
        (by rw [hk4 xA (by decide) (by decide), hk3 xA (by decide), hk2 xA (by decide) (by decide)])
        (by rw [hk4 xS (by decide) (by decide), hk3 xS (by decide), hS2, hstep.1])
        (fun x hx => by rw [hmem_eq, memW_lt m (by omega), hm1]),
      (hregs regHp (by decide) (by decide) (by decide)).trans hH0,
      (hregs xD (by decide) (by decide) (by decide)).trans hD0,
      by rw [hP4]; omega, (hregs xE (by decide) (by decide) (by decide)).trans hE0,
      by rw [hmem_eq, memW_lt m (by omega), ← hm0_eq]; exact hm_hdr,
      fun x hx => by rw [hmem_eq, memW_lt m (by omega), ← hm0_eq]; exact hpre0 x hx,
      fun t ht => by
        rw [hmem_eq]; by_cases htt : t < P
        · rw [sb_memW_lt hw0 m (h + 1) P _ t htt, ← hm0_eq]; exact hbits0 t htt
        · obtain ⟨r, rfl⟩ : ∃ r, t = P + r := ⟨t - P, by omega⟩
          rw [sb_memW_field hw0 m (h + 1) P _ r (by omega) hinv_m]; exact hstep.2 r (by omega),
      by rw [hmem_eq, show 8 * (32 - k) = P + 8 by omega]; exact memW_inv hw0 m (h + 1) P gv' 8 (by omega) hg'8 hinv_m⟩
  obtain ⟨gL, hgL⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.eq xP xE)
    (SeedDeconvInv w dst fp hp0 a h S0 K seed m0 m_pre q0 bs_all) (fun _ => 42) hbr hj
    (fun _ _ pc' hI => ⟨hI.1, hI.2.1, readSt_goto pc' hI.2.2.1, hI.2.2.2⟩)
    (fun _ _ ⟨_, _, _, _, _, hP, hE, _⟩ => by simp [condHolds, hP, hE])
    (fun _ _ _ ⟨hk, _, _, _, _, hP, hE, _⟩ => by simp [condHolds, hP, hE]; omega) hB 32
  exact ⟨gL, hgL.mono' (fun _ h => h) (fun _ _ _ h => h) (by decide)⟩

set_option linter.unusedSimpArgs false in
private theorem readSeedKey_det (o dst : Nat) (hb : BlockAt p o (readSeedKeyCode o))
    (fp hp0 a h S0 : Nat) (seed : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat)
    (bs_all : List Bool) (hw : 16 ≤ w) (hS_end : S0 + 9 * seed.length + 10 ≤ bs_all.length)
    (hseed_eq : ∀ t (ht : t < 9 * seed.length + 1),
      bs_all[S0 + t]'(by omega) = (BitCodec.encode seed)[t]'(by rw [encode_bytes_len]; exact ht))
    (hfL : Fits w bs_all.length) (hfh : Fits w (h + 1 + wordsFor w 256 + 1)) :
    ∃ g, DetB (spec := spec) w M p o 110
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp = h) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 9 * seed.length + 1) c' ∧
        c'.data.regs regHp = h + 1 + wordsFor w 256 ∧ c'.data.regs xF = h ∧
        BlobAt w c'.data.mem (hp0 + 30) (c'.data.regs regHp) h (BitCodec.encode (bytesToKey32 seed)) ∧
        AgreeOn 0 h c.data.mem c'.data.mem) (1450 + 26 * seed.length) := by
  have hw0 : 0 < w := by omega
  let pre : List (RAMInstr numRegs) :=
    [.const u4 1, .const u5 8, .bin .shiftLeft xE u4 u5, .store regHp xE,
     .bin .add xD regHp u4, .const xP 0, .store xD xP]
  let post : List (RAMInstr numRegs) :=
    [.copy xF regHp, .const u4 1, .const u5 8, .bin .shiftLeft u3 u4 u5,
     .bin .sub u3 u3 u4, .bin .div u3 u3 xW, .const u4 2,
     .bin .add regHp regHp u4, .bin .add regHp regHp u3]
  refine det_param _ (fun c => c.data.mem)
    (fun m_pre c => (ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp = h) ∧ c.data.mem = m_pre) _
    (fun c hc => ⟨hc, rfl⟩) (fun m_pre => ?_)
  set K := seed.length
  by_cases ha_ok : a + wordsFor w bs_all.length ≤ hp0 ∧ hp0 + 30 ≤ h
  swap; · exact det_vac_of fun _ ⟨⟨hc, hH⟩, _⟩ => ha_ok ⟨hc.ahp, hH ▸ hc.hp⟩
  have hf256 : Fits w 256 := fits_two_pow_le hw (by norm_num)
  have hsh8 : (1 : Nat) <<< 8 = 256 := by decide
  have hdiv_le : 256 / w ≤ wordsFor w 256 := div_le_wordsFor hw0
  have hwf256 : wordsFor w 256 = 255 / w + 1 := wordsFor_eq hw0 (by norm_num)
  have hPre : DetB (spec := spec) w M p o 7
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp = h ∧ c.data.mem = m_pre)
      (execs pre) (fun _ c' => SeedDeconvInv w dst fp hp0 a h S0 K seed m0 m_pre q0 bs_all 32 c') 7 :=
    (det_rd_alloc (spec := spec) (M := M) (P := fun c => c.data.regs regHp = h ∧ c.data.mem = m_pre)
      (Q := fun _ c' => c'.data.regs regHp = h ∧ c'.data.regs xD = h + 1 ∧ c'.data.regs xP = 0 ∧
        c'.data.regs xE = 256 ∧ c'.data.mem = Function.update (Function.update m_pre h 256) (h + 1) 0)
      pre 7 hb.left.left.left w dst fp hp0 a S0 m0 q0 bs_all
      (fun _ _ ⟨hH, _⟩ => by
        gsafe [pre, hH, hsh8]
        exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), hf256,
          fits_mono hfh (by omega), fits_two_pow_le hw (by norm_num)⟩)
      (fun _ _ ⟨hH, _⟩ => by gsimp [pre, hH]; omega)
      (fun c _ ⟨hH, hm⟩ x hx => by
        have hm' : (execs pre c).data.mem = Function.update (Function.update m_pre h 256) (h + 1) 0 := by gsimp [pre, hH, hm, hsh8]
        rw [hm', hm]; upd_ne)
      (fun _ _ ⟨hH, hm⟩ => ⟨by gsimp [pre, hH], by gsimp [pre, hH], by gsimp [pre],
        by gsimp [pre], by gsimp [pre, hH, hm, hsh8]⟩)).mono'
      (fun _ h => h) (fun _ _ _ ⟨hR, hH, hD, hP, hE, hm⟩ =>
        ⟨le_rfl, rfl, by simpa [Nat.sub_self] using hR, hH, hD, by simpa using hP, hE,
         by rw [hm]; upd_ne, fun x hx => by rw [hm]; upd_ne, fun _ ht => by simp at ht,
         by simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_div, Nat.zero_mod, Nat.add_zero, Nat.pow_zero]
            rw [hm]; upd_ne; omega⟩) le_rfl
  obtain ⟨gD, hgD⟩ := seedDeconvLoop_det (spec := spec) (M := M) (o + 7) dst
    (by simpa [readSeedKeyCode, pre] using hb.left.left.right) fp hp0 a h S0 K seed m0 m_pre q0 bs_all hw rfl
    hS_end hseed_eq hfL (fits_mono hfh (by generalize 256 / w = q at hdiv_le ⊢; omega))
  set S_mid := S0 + 9 * min 32 K; set m_rem := K - min 32 K
  have hS_rem_eq : S_mid + 9 * m_rem = S0 + 9 * K := by omega
  obtain ⟨gSk, hgSk⟩ := skipBytesTail_det (spec := spec) (M := M) (o + 51) dst
    (by simpa [readSeedKeyCode, pre, Nat.add_assoc] using hb.left.right) fp hp0 a S_mid m_rem m0 q0 bs_all hw (by omega)
    (fun j hj => by rw [getElem_idx_eq bs_all (by omega : S_mid + 9 * j = S0 + 9 * (min 32 K + j)),
      hseed_eq (9 * (min 32 K + j)) (by omega)]; exact encode_bytes_tag seed (min 32 K + j) (by omega))
    (by rw [getElem_idx_eq bs_all hS_rem_eq, hseed_eq (9 * K) (by omega)]; exact encode_bytes_term seed)
    hfL (fits_mono hfh (by omega))
  have hPost : DetB (spec := spec) w M p (o + 101) 9
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 9 * K + 1) c ∧
        c.data.regs regHp = h ∧ c.data.mem h = 256 ∧ (∀ x < h, c.data.mem x = m_pre x) ∧
        (∀ t < 256, sb w c.data.mem (h + 1) t = dB seed t)) (execs post)
      (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 9 * K + 1) c' ∧
        c'.data.regs regHp = h + 1 + wordsFor w 256 ∧ c'.data.regs xF = h ∧
        BlobAt w c'.data.mem (hp0 + 30) (c'.data.regs regHp) h (BitCodec.encode (bytesToKey32 seed)) ∧
        AgreeOn 0 h m_pre c'.data.mem) 9 :=
    det_rd_alloc (spec := spec) (M := M)
      (P := fun c => c.data.regs regHp = h ∧ c.data.mem h = 256 ∧ (∀ x < h, c.data.mem x = m_pre x) ∧
        (∀ t < 256, sb w c.data.mem (h + 1) t = dB seed t))
      (Q := fun _ c' => c'.data.regs regHp = h + 1 + wordsFor w 256 ∧ c'.data.regs xF = h ∧
        BlobAt w c'.data.mem (hp0 + 30) (c'.data.regs regHp) h (BitCodec.encode (bytesToKey32 seed)) ∧
        AgreeOn 0 h m_pre c'.data.mem)
      post 9 (by simpa [readSeedKeyCode, pre, post, Nat.add_assoc] using hb.right)
      w dst fp hp0 a (S0 + 9 * K + 1) m0 q0 bs_all
      (fun _ hR ⟨hH, _⟩ => by
        gsafe [post, hH, hR.xw, hsh8]
        exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), hf256,
          fits_mono hf256 (by omega), fits_mono hf256 (le_trans (Nat.div_le_self _ _) (by omega)),
          fits_two_pow_le hw (by norm_num), fits_mono hfh (by omega),
          fits_mono hfh (by change h + 2 + 255 / w ≤ h + 1 + wordsFor w 256 + 1; generalize 255 / w = q at hwf256 ⊢; omega)⟩)
      (fun _ hR ⟨hH, _⟩ => by gsimp [post, hH, hR.xw, hsh8]; rw [show (256 : Nat) - 1 = 255 from rfl]; generalize 255 / w = q; omega)
      (fun _ _ _ _ _ => rfl)
      (fun c hR ⟨hH, hm_hdr, hpre0, hbits0⟩ =>
        have hH' : (execs post c).data.regs regHp = h + 1 + wordsFor w 256 := by
          gsimp [post, hH, hR.xw, hsh8]; change h + 2 + 255 / w = _; generalize 255 / w = q at hwf256 ⊢; omega
        have hm' : (execs post c).data.mem = c.data.mem := rfl
        have hunp : unpackWords w c.data.mem (h + 1) (BitCodec.encode (bytesToKey32 seed)).length =
            BitCodec.encode (bytesToKey32 seed) := by
          rw [encode_bytesToKey32_eq_deframe, unpackWords_eq_iff_sb hw0 c.data.mem (h + 1) (deframe 32 seed)]
          intro t ht; rw [deframe_length] at ht; simp only [deframe, List.getElem_ofFn]; exact hbits0 t ht
        ⟨hH', by gsimp [post, hH], by
          rw [hH', hm']; exact ⟨by rw [hm_hdr, encode_bv_length], ha_ok.2, by rw [encode_bv_length], hunp⟩,
          fun x _ hx => hm' ▸ hpre0 x hx⟩)
  have h12 := det_chain (det_pre hPre (P' := fun c => (ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp = h) ∧ c.data.mem = m_pre) fun _ h => ⟨h.1.1, h.1.2, h.2⟩) hgD (ltot := 51)
  have h123 : DetB (spec := spec) w M p o 101 _ _
      (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 9 * K + 1) c' ∧
        c'.data.regs regHp = h ∧ c'.data.mem h = 256 ∧ (∀ x < h, c'.data.mem x = m_pre x) ∧
        (∀ t < 256, sb w c'.data.mem (h + 1) t = dB seed t)) ((7 + (32 * 44 + 1)) + (26 * m_rem + 25)) :=
    (DetB.len_eq (len' := 101) (det_seq h12 hgSk (fun _ _ _ hI => by simpa [Nat.sub_zero] using hI.2.2.1)) rfl).mono'
      (fun _ h => h) (fun _ _ _ ⟨⟨_, _, _, hH1, _, _, _, hm_h1, hpre1, hbits1, _⟩, ⟨hR2, hm2, hk2⟩⟩ =>
        ⟨hS_rem_eq ▸ hR2, (hk2 regHp (by decide) (by decide)).trans hH1, (congrFun hm2 h).trans hm_h1,
         fun x hx => (congrFun hm2 x).trans (hpre1 x hx),
         fun t ht => by unfold sb; rw [hm2]; exact hbits1 t (by simpa using ht)⟩) le_rfl
  exact ⟨_, (det_chain_le h123 hPost (ltot := 110) (ttot := 1450 + 26 * seed.length)).mono' (fun _ h => h)
    (fun _ _ ⟨_, hm⟩ ⟨hR', hH', hxF', hbl, hag⟩ _ => ⟨hR', hH', hxF', hbl, hm ▸ hag⟩) le_rfl⟩

/-! ### `readBytesBlobCode`: scans & copies `pqSt : B 32` (`BitCopy.copyLoop` + `emitFalseCode`) -/

@[expose] def readBytesPrepCode : List (RAMInstr numRegs) :=
  [.copy xE xS, .copy xS xF, .bin .sub u3 xE xS, .const u4 1, .bin .add u3 u3 u4,
   .store regHp u3, .bin .add xD regHp u4, .const xP 0, .store xD xP]

@[expose] def readBytesPostCode : List (RAMInstr numRegs) :=
  [.copy xF regHp, .const u4 1, .bin .add xS xS u4, .bin .sub u3 xP u4,
   .bin .div u3 u3 xW, .const u4 2, .bin .add regHp regHp u4, .bin .add regHp regHp u3]

@[expose] def readBytesBlobCode (o : Nat) : List (RAMInstr numRegs) :=
  [.copy xF xS] ++ scanBytesCode (o + 1) ++ readBytesPrepCode ++
  copyLoop (o + 58) ++ emitFalseCode ++ readBytesPostCode

@[simp] theorem readBytesPrepCode_length : readBytesPrepCode.length = 9 := rfl
@[simp] theorem readBytesPostCode_length : readBytesPostCode.length = 8 := rfl
@[simp] theorem readBytesBlobCode_length (o : Nat) : (readBytesBlobCode o).length = 121 := rfl

set_option linter.unusedSimpArgs false in
private theorem readBytesBlob_det (o dst : Nat) (hb : BlockAt p o (readBytesBlobCode o))
    (fp hp0 a h S0 : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat)
    (bs_all : List Bool) (hw : 16 ≤ w) (hS_end : S0 + (BitCodec.encode bs).length ≤ bs_all.length)
    (hbs_eq : ∀ t (ht : t < (BitCodec.encode bs).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode bs)[t]'ht)
    (hfL : Fits w bs_all.length) (hf_enc : Fits w (BitCodec.encode bs).length)
    (hfh : Fits w (h + 1 + wordsFor w (BitCodec.encode bs).length + 1)) :
    ∃ g, DetB (spec := spec) w M p o 121
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp = h) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode bs).length) c' ∧
        c'.data.regs regHp = h + 1 + wordsFor w (BitCodec.encode bs).length ∧ c'.data.regs xF = h ∧
        BlobAt w c'.data.mem (hp0 + 30) (c'.data.regs regHp) h (BitCodec.encode bs) ∧
        AgreeOn 0 h c.data.mem c'.data.mem) (64 * bs.length + 65) := by
  have hw0 : 0 < w := by omega
  set K := bs.length
  have henc_len : (BitCodec.encode bs).length = 9 * K + 1 := by rw [encode_eq_fl, List.length_append, fl_length]; rfl
  refine det_param _ (fun c => (c.data.mem, c.data.regs))
    (fun mr c => (ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp = h) ∧
      c.data.mem = mr.1 ∧ c.data.regs = mr.2) _ (fun c hc => ⟨hc, rfl, rfl⟩) (fun ⟨m_pre, rs_pre⟩ => ?_)
  by_cases ha_ok : a + wordsFor w bs_all.length ≤ hp0 ∧ hp0 + 30 ≤ h
  swap; · exact det_vac_of fun _ ⟨⟨hc, hH⟩, _⟩ => ha_ok ⟨hc.ahp, hH ▸ hc.hp⟩
  have h1 := det_rd_noS (spec := spec) (M := M) (P := fun c => c.data.regs regHp = h ∧ c.data.mem = m_pre ∧ c.data.regs = rs_pre)
    (Q := fun _ c' => c'.data.regs regHp = h ∧ c'.data.regs xF = S0 ∧ c'.data.mem = m_pre ∧
      ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xF → c'.data.regs i = rs_pre i)
    [.copy xF xS] 1 hb.left.left.left.left.left w dst fp hp0 a S0 S0 m0 q0 bs_all
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun c hR _ => by gsimp [hR.s])
    (fun c hR ⟨hH, hm, hrs⟩ => ⟨by gsimp [hH], by gsimp [hR.s], hm, fun i _ _ hnf => by gsimp [hnf, hrs]⟩)
  obtain ⟨gSc, hgSc⟩ := scanBytes_det (spec := spec) (M := M) (o + 1) dst
    (by simpa [readBytesBlobCode] using hb.left.left.left.left.right) fp hp0 a S0 K m0 q0 bs_all hw (by omega)
    (fun j hj => by rw [hbs_eq (9 * j) (by omega)]; exact encode_bytes_tag bs j hj)
    (by rw [hbs_eq (9 * K) (by omega)]; exact encode_bytes_term bs) hfL (fits_mono hfh (by omega))
  let m_prep := Function.update (Function.update m_pre h (9 * K + 1)) (h + 1) 0
  let rs_copy := Function.update (Function.update (Function.update rs_pre xF S0) xD (h + 1)) xE (S0 + 9 * K)
  have h3 : DetB (spec := spec) w M p (o + 49) 9
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 9 * K) c ∧ c.data.regs regHp = h ∧
        c.data.regs xF = S0 ∧ c.data.mem = m_pre ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xF → c.data.regs i = rs_pre i)
      (execs readBytesPrepCode) (fun _ c' => CopyInv w a (h + 1) S0 0 K m_prep rs_copy q0 K c') 9 := by
    refine (det_straight (spec := spec) (w := w) (M := M) (p := p) readBytesPrepCode (o + 49)
      (by simpa [readBytesBlobCode, Nat.add_assoc] using hb.left.left.left.right)).mono'
      (fun c ⟨hR, hH, hxF, _⟩ => by
        gsafe [readBytesPrepCode, hR.s, hxF, hH, Nat.add_sub_cancel_left]
        exact ⟨fits_mono hf_enc (by omega), fits_two_pow_le hw (by norm_num), henc_len ▸ hf_enc,
          fits_mono hfh (by omega), fits_two_pow_le hw (by norm_num)⟩)
      (fun c _ ⟨hR, hH, hxF, hm, hrs⟩ _ => by
        have hm_eq : (execs readBytesPrepCode c).data.mem = m_prep := by
          gsimp [readBytesPrepCode, m_prep, hR.s, hxF, hH, hm, Nat.add_sub_cancel_left]
        have hkeep : ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → i ≠ xE → i ≠ xD →
            (execs readBytesPrepCode c).data.regs i = c.data.regs i := fun i hi h1 h2 h3 h4 => by
          have h13 : i ≠ u3 := fun h' => by subst h'; simp at hi
          have h14 : i ≠ u4 := fun h' => by subst h'; simp at hi
          gsimp [readBytesPrepCode, h1, h2, h3, h4, h13, h14]
        refine ⟨le_rfl, by simp [readBytesPrepCode, hR.1], (hkeep xW (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.xw,
          (hkeep xMask (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.2.1,
          (hkeep xA (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.1,
          by gsimp [readBytesPrepCode, hH], by gsimp [readBytesPrepCode, hR.s],
          (hkeep xB (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.1,
          by gsimp [readBytesPrepCode, hxF, Nat.sub_self, Nat.mul_zero, Nat.add_zero], by gsimp [readBytesPrepCode, Nat.sub_self], ?_,
          fun _ _ => congrFun hm_eq _, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ ht => by simp at ht,
          by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.zero_div, Nat.zero_mod, Nat.pow_zero]; rw [hm_eq]; simp [m_prep]⟩
        intro i hi hns hnp
        by_cases hiD : i = xD
        · subst hiD; gsimp [readBytesPrepCode, rs_copy, hH]
        · by_cases hiE : i = xE
          · subst hiE; gsimp [readBytesPrepCode, rs_copy, hR.s]
          · by_cases hiF : i = xF
            · subst hiF; rw [hkeep xF (by decide) (by decide) (by decide) (by decide) (by decide), hxF]; simp +decide [rs_copy]
            · rw [hkeep i hi hns hnp hiE hiD, hrs i hi hns hiF]; simp [rs_copy, hiD, hiE, hiF]) le_rfl
  have hdiv_9K : (9 * K) / w < wordsFor w (BitCodec.encode bs).length := div_lt_wordsFor hw0 (by omega)
  obtain ⟨gCp, hgCp⟩ := copyLoop_det (spec := spec) (M := M) (o + 58)
    (by simpa [readBytesBlobCode, readBytesPrepCode, Nat.add_assoc] using hb.left.left.right) a (h + 1) S0 0 K m_prep rs_copy q0 hw
    (fits_mono hfL (by omega)) (fits_mono hfh (by have hd := div_lt_wordsFor hw0 (show S0 + 9 * K < bs_all.length by omega); generalize (S0 + 9 * K) / w = q at hd ⊢; omega))
    (fits_mono hf_enc (by omega)) (fits_mono hfh (by simp only [Nat.zero_add]; generalize (9 * K) / w = q at hdiv_9K ⊢; omega))
    (fun i hi => by have hd := div_lt_wordsFor hw0 (show i < bs_all.length by omega); generalize i / w = qi at hd ⊢; omega)
  have hbFalse : BlockAt p (o + 96) ([.const u3 0] ++ emitFieldCode 1) := by
    simpa [readBytesBlobCode, readBytesPrepCode, emitFalseCode, Nat.add_assoc] using hb.left.right
  obtain ⟨g5, hg5⟩ : ∃ gF, DetB (spec := spec) w M p (o + 96) 17 (CopyInv w a (h + 1) S0 0 K m_prep rs_copy q0 0) gF
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs xW = w ∧ c'.data.regs xMask = 2 ^ w - 1 ∧
        c'.data.regs xA = a ∧ c'.data.regs xB = 511 ∧ c'.data.regs xS = S0 + 9 * K ∧ c'.data.regs xP = 9 * K + 1 ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → c'.data.regs i = rs_copy i) ∧
        (∀ x < h + 1, c'.data.mem x = m_prep x) ∧
        (∀ t < 9 * K + 1, sb w c'.data.mem (h + 1) t = if t < 9 * K then sb w m_prep a (S0 + t) else false)) 17 := by
    refine det_param _ (fun c => c.data.mem)
      (fun m c => CopyInv w a (h + 1) S0 0 K m_prep rs_copy q0 0 c ∧ c.data.mem = m) _ (fun c hc => ⟨hc, rfl⟩) (fun m => ?_)
    have hFc : DetB (spec := spec) w M p (o + 96) 1 (fun _ => True) (execs [.const u3 0])
        (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = 0 ∧ Keep c c') 1 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u3 0] (o + 96) hbFalse.left).mono'
        (fun _ _ => ⟨fits_two_pow_le hw (by norm_num), trivial⟩)
        (fun _ _ _ _ => ⟨by simp, rfl, by simp [exec, set_regs], fun i hi => by
          have h13 : i ≠ u3 := fun h' => by subst h'; simp at hi
          simp [exec, set_regs, Function.update_apply, h13]⟩) le_rfl
    have hFw := wr_det (spec := spec) (M := M) (o + 97) hbFalse.right.left (h + 1) (9 * K) 0 hw (by norm_num)
      (fits_mono hfh (by generalize (9 * K) / w = q at hdiv_9K ⊢; omega)) (fits_mono hf_enc (by omega))
    have hFs : DetB (spec := spec) w M p (o + 111) 2 (fun c => c.data.regs xP = 9 * K) (execs [.const u5 1, .bin .add xP xP u5])
        (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.data.regs xP = 9 * K + 1 ∧
          ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i) 2 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u5 1, .bin .add xP xP u5] (o + 111)
        (by simpa [emitFieldCode, Nat.add_assoc] using hbFalse.right.right)).mono'
        (fun _ hP => by gsafe [hP]; exact ⟨fits_two_pow_le hw (by norm_num), by rwa [← henc_len]⟩)
        (fun _ _ hP _ => ⟨by simp, rfl, by gsimp [hP], fun i hi hnp => by
          have h15 : i ≠ u5 := fun h' => by subst h'; simp at hi
          gsimp [hnp, h15]⟩) le_rfl
    have h12 := DetB.len_eq (len' := 15) (det_seq
      (hFc.mono' (Pre' := fun c => CopyInv w a (h + 1) S0 0 K m_prep rs_copy q0 0 c ∧ c.data.mem = m)
        (Q' := fun c c' => (c'.queries = c.queries ∧ c'.data.mem = m ∧ c'.data.regs u3 = 0 ∧ Keep c c') ∧
          CopyInv w a (h + 1) S0 0 K m_prep rs_copy q0 0 c ∧ c.data.mem = m)
        (fun _ _ => trivial) (fun _ _ h ⟨hq, hm', hu3, hk⟩ => ⟨⟨hq, hm'.trans h.2, hu3, hk⟩, h⟩) le_rfl)
      hFw (fun _ _ _ ⟨⟨_, hm1, hu3, hk1⟩, hI, hm⟩ =>
        ⟨(hk1 xW (by decide)).trans hI.2.2.1, (hk1 xD (by decide)).trans hI.2.2.2.2.2.1,
         by rw [hk1 xP (by decide)]; simpa [Nat.sub_zero] using hI.2.2.2.2.2.2.2.2.2.1,
         hu3, by rw [hm1, ← hm]; simpa [Nat.sub_zero] using hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)) rfl
    have hAll := DetB.len_eq (len' := 17) (det_seq h12 hFs
      (fun _ _ _ ⟨⟨⟨_, _, _, hk1⟩, hI, _⟩, ⟨_, _, hk2⟩⟩ => by rw [hk2 xP (by decide), hk1 xP (by decide)]; simpa [Nat.sub_zero] using hI.2.2.2.2.2.2.2.2.2.1)) rfl
    exact ⟨_, hAll.mono' (fun _ h => h) (fun c _ ⟨hI, hm⟩ ⟨⟨⟨⟨hq1, hm1, _, hk1⟩, _, _⟩, ⟨hq2, hm2, hk2⟩⟩, ⟨hq3, hm3, hP3, hk3⟩⟩ _ =>
      have hmem : (execs [.const u5 1, .bin .add xP xP u5] (execs wrCode (execs [.const u3 0] c))).data.mem = memW w m (h + 1) (9 * K) 0 := by
        rw [hm3, hm2, hm1]
      have hinv_m : m (h + 1 + (9 * K) / w) < 2 ^ ((9 * K) % w) := by
        rw [← hm]; simpa [Nat.sub_zero] using hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      ⟨by rw [hq3, hq2, hq1, hI.2.1], by rw [hk3 xW (by decide) (by decide), hk2 xW (by decide), hk1 xW (by decide)]; exact hI.2.2.1,
       by rw [hk3 xMask (by decide) (by decide), hk2 xMask (by decide), hk1 xMask (by decide)]; exact hI.2.2.2.1,
       by rw [hk3 xA (by decide) (by decide), hk2 xA (by decide), hk1 xA (by decide)]; exact hI.2.2.2.2.1,
       by rw [hk3 xB (by decide) (by decide), hk2 xB (by decide), hk1 xB (by decide)]; exact hI.2.2.2.2.2.2.2.1,
       by rw [hk3 xS (by decide) (by decide), hk2 xS (by decide), hk1 xS (by decide)]; simpa [Nat.sub_zero] using hI.2.2.2.2.2.2.2.2.1,
       hP3, fun i hi hns hnp => by rw [hk3 i hi hnp, hk2 i hi, hk1 i hi]; exact hI.2.2.2.2.2.2.2.2.2.2.1 i hi hns hnp,
       fun x hx => by rw [hmem, memW_lt m hx, ← hm]; exact hI.2.2.2.2.2.2.2.2.2.2.2.1 x hx,
       fun t ht => by
         rw [hmem]; by_cases htt : t < 9 * K
         · simp only [htt, ite_true]; rw [sb_memW_lt hw0 m (h + 1) (9 * K) 0 t htt, ← hm]
           simpa [Nat.zero_add] using hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by simpa [Nat.sub_zero] using htt)
         · have ht_eq : t = 9 * K := by omega
           subst ht_eq; simp only [lt_irrefl, ite_false]
           simpa using sb_memW_field hw0 m (h + 1) (9 * K) 0 0 (by omega) hinv_m⟩) le_rfl⟩
  have hwf_bs : wordsFor w (BitCodec.encode bs).length = (9 * K) / w + 1 := by rw [henc_len, wordsFor_eq hw0 (by omega)]; rfl
  have hPost : DetB (spec := spec) w M p (o + 113) 8
      (fun c => c.queries = q0 ∧ c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a ∧ c.data.regs xB = 511 ∧ c.data.regs xS = S0 + 9 * K ∧ c.data.regs xP = 9 * K + 1 ∧
        c.data.regs regFp = fp ∧ c.data.regs regHp = h ∧ (∀ x < h + 1, c.data.mem x = m_prep x) ∧
        (∀ t < 9 * K + 1, sb w c.data.mem (h + 1) t = if t < 9 * K then sb w m_prep a (S0 + t) else false))
      (execs readBytesPostCode)
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs xW = w ∧ c'.data.regs xMask = 2 ^ w - 1 ∧
        c'.data.regs xA = a ∧ c'.data.regs xB = 511 ∧ c'.data.regs xS = S0 + (BitCodec.encode bs).length ∧
        c'.data.regs regFp = fp ∧ c'.data.regs regHp = h + 1 + wordsFor w (BitCodec.encode bs).length ∧
        c'.data.regs xF = h ∧ (∀ x < h + 1, c'.data.mem x = m_prep x) ∧
        (∀ t < 9 * K + 1, sb w c'.data.mem (h + 1) t = if t < 9 * K then sb w m_prep a (S0 + t) else false)) 8 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) readBytesPostCode (o + 113)
      (by simpa [readBytesBlobCode, readBytesPrepCode, emitFalseCode, wrCode, emitFieldCode, Nat.add_assoc] using hb.right)).mono'
      (fun c ⟨_, hW', _, _, _, hS', hP', _, hH, _⟩ => by
        gsafe [readBytesPostCode, hW', hS', hP', hH, Nat.add_sub_cancel]
        exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfL (by omega), fits_mono hf_enc (by omega),
          fits_mono hf_enc (le_trans (Nat.div_le_self _ _) (by omega)), fits_two_pow_le hw (by norm_num),
          fits_mono hfh (by omega), fits_mono hfh (by generalize (9 * K) / w = q at hwf_bs ⊢; omega)⟩)
      (fun c _ ⟨hq0', hW', hM', hA', hB', hS', hP', hF, hH, hlow_m, hbits_m⟩ _ =>
        have ⟨hq_p, hr_p⟩ := execs_preserves (keep := fun i => decide (i = regFp ∨ i = xW ∨ i = xMask ∨ i = xA ∨ i = xB)) readBytesPostCode c rfl
        have ⟨_, hm_p⟩ := execs_noStore readBytesPostCode c rfl
        ⟨hq_p.trans hq0', (hr_p xW rfl).trans hW', (hr_p xMask rfl).trans hM', (hr_p xA rfl).trans hA',
         (hr_p xB rfl).trans hB', by gsimp [readBytesPostCode, hS', henc_len]; omega,
         (hr_p regFp rfl).trans hF, by gsimp [readBytesPostCode, hH, hP', hW', Nat.add_sub_cancel]; generalize (9 * K) / w = q at hwf_bs ⊢; omega,
         by gsimp [readBytesPostCode, hH], fun x hx => (congrFun hm_p x).trans (hlow_m x hx),
         fun t ht => by unfold sb; rw [hm_p]; exact hbits_m t ht⟩) le_rfl
  have h12 : DetB (spec := spec) w M p o 49 _ _
      (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 9 * K) c' ∧ c'.data.regs regHp = h ∧
        c'.data.regs xF = S0 ∧ c'.data.mem = m_pre ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xF → c'.data.regs i = rs_pre i) (26 * K + 24) :=
    (det_seq (det_pre h1 (P' := fun c => (ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp = h) ∧ c.data.mem = m_pre ∧ c.data.regs = rs_pre) fun _ h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩) hgSc (fun _ _ _ h => h.1)).mono'
      (fun _ h => h) (fun _ _ _ ⟨⟨_, _, _, _, hxF1, hm1, hrs1⟩, ⟨hR2, hm2, hk2⟩⟩ =>
        ⟨hR2, (hk2 regHp (by decide) (by decide)).trans (by assumption),
         (hk2 xF (by decide) (by decide)).trans hxF1, hm2.trans hm1,
         fun i hi hns hnf => (hk2 i hi hns).trans (hrs1 i hi hns hnf)⟩) (by omega)
  have h12345 := det_chain (det_chain (det_chain h12 h3 (ltot := 58)) hgCp (ltot := 96)) hg5 (ltot := 113)
  have h12345' : DetB (spec := spec) w M p o 113 _ _
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs xW = w ∧ c'.data.regs xMask = 2 ^ w - 1 ∧
        c'.data.regs xA = a ∧ c'.data.regs xB = 511 ∧ c'.data.regs xS = S0 + 9 * K ∧ c'.data.regs xP = 9 * K + 1 ∧
        c'.data.regs regFp = fp ∧ c'.data.regs regHp = h ∧ (∀ x < h + 1, c'.data.mem x = m_prep x) ∧
        (∀ t < 9 * K + 1, sb w c'.data.mem (h + 1) t = if t < 9 * K then sb w m_prep a (S0 + t) else false))
      (64 * K + 51) :=
    h12345.mono' (fun _ h => h) (fun _ _ ⟨⟨hR0, hH0⟩, _, hrs0⟩ ⟨hq, hW', hM', hA', hB', hS', hP', hrs5, hlow5, hbits5⟩ =>
      ⟨hq, hW', hM', hA', hB', hS', hP',
       by rw [hrs5 regFp (by decide) (by decide) (by decide)]; gsimp [rs_copy]; rw [← hrs0]; exact hR0.fp,
       by rw [hrs5 regHp (by decide) (by decide) (by decide)]; gsimp [rs_copy]; rw [← hrs0]; exact hH0,
       hlow5, hbits5⟩) (by omega)
  refine ⟨_, (det_chain_le h12345' hPost (ltot := 121) (ttot := 64 * K + 65)).mono' (fun _ h => h)
    (fun c _ ⟨⟨hR0, _⟩, hm0_pre, _⟩ ⟨hq, hW', hM', hA', hB', hS', hF, hH_new, hxF, hlow_end, hbits_end⟩ _ => ?_) le_rfl⟩
  dsimp only at hm0_pre
  obtain ⟨_, _, _, _, _, _, _, _, hm_dst, hlow, hsb0, ha_hp0, hfp_a⟩ := hR0
  set c' := execs readBytesPostCode (g5 (gCp (execs readBytesPrepCode (gSc (execs [.copy xF xS] c)))))
  have hm_lt_h : ∀ x < h, c'.data.mem x = m_pre x := fun x hx => by
    rw [hlow_end x (by omega)]; dsimp only [m_prep]; upd_ne
  have hunp : unpackWords w c'.data.mem (h + 1) (BitCodec.encode bs).length = BitCodec.encode bs :=
    (unpackWords_eq_iff_sb hw0 c'.data.mem (h + 1) (BitCodec.encode bs)).mpr fun t ht => by
      rw [hbits_end t (by omega)]
      by_cases htt : t < 9 * K
      · simp only [htt, ite_true]
        have hd := div_lt_wordsFor hw0 (show S0 + t < bs_all.length by omega)
        have hmprep_a : m_prep (a + (S0 + t) / w) = m0 (a + (S0 + t) / w) := by
          dsimp only [m_prep]; upd_ne; rw [← hm0_pre]
          exact hlow (a + (S0 + t) / w) (by generalize (S0 + t) / w = qt at hd ⊢; omega) (by generalize (S0 + t) / w = qt at hd ⊢; omega)
        unfold sb; rw [hmprep_a]; exact (hsb0 (S0 + t) (by omega)).trans (hbs_eq t ht)
      · have ht_eq : t = 9 * K := by omega
        subst ht_eq; simp only [lt_irrefl, ite_false]; exact (encode_bytes_term bs).symm
  exact ⟨⟨hq, hF, by rw [hH_new]; omega, hW', hM', hB', hA', hS',
    by rw [hm_lt_h (fp + dst) (by omega), ← hm0_pre]; exact hm_dst,
    fun x hx hne => by rw [hm_lt_h x (by omega), ← hm0_pre]; exact hlow x hx hne,
    hsb0, ha_hp0, hfp_a⟩, hH_new, hxF,
    ⟨by rw [hlow_end h (by omega), henc_len]; dsimp only [m_prep]; upd_ne, ha_ok.2, by rw [hH_new], hunp⟩,
    fun x _ hx => (hm_lt_h x hx).trans (congrFun hm0_pre.symm x)⟩

end ReadSeedAndBytes

/-! ## 5. `readNatCode`: 4-bit unspread reader (`39` steps / 4 bits) + 1-bit tail reader -/

section ReadNat

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

@[expose] def natInitPreCode : List (RAMInstr numRegs) :=
  [.const xD 0, .const xP 0, .const u4 4, .const xE 5, .bin .shiftLeft xE xE u4,
   .const u5 5, .bin .add xE xE u5, .const xF 3, .bin .shiftLeft xF xF u4,
   .const u5 3, .bin .add xF xF u5]

@[expose] def natInitCode : List (RAMInstr numRegs) := natInitPreCode ++ rdCode ++ [.bin .and u5 u3 xE]

@[expose] def nat4StepPreCode : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .shiftRight u2 u3 u4, .bin .and u2 u2 xE, .bin .shiftRight u1 u2 u4,
   .bin .or u2 u2 u1, .bin .and u2 u2 xF, .const u4 2, .bin .shiftRight u1 u2 u4,
   .bin .or u2 u2 u1, .const u4 15, .bin .and u2 u2 u4, .bin .shiftLeft u2 u2 xP,
   .bin .add xD xD u2, .const u4 4, .bin .add xP xP u4, .const u4 8, .bin .add xS xS u4]

@[expose] def nat4BodyCode : List (RAMInstr numRegs) := nat4StepPreCode ++ rdCode ++ [.bin .and u5 u3 xE]
@[expose] def nat4Loop (oL : Nat) : List (RAMInstr numRegs) := .branch (.lt u5 xE) (oL + 39) :: nat4BodyCode ++ [.jump oL]
@[expose] def nat1PrepCode : List (RAMInstr numRegs) := [.const u4 1, .bin .and u5 u3 u4, .const u4 0]

@[expose] def nat1StepPreCode : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .shiftRight u2 u3 u4, .bin .and u2 u2 u4, .bin .shiftLeft u2 u2 xP,
   .bin .add xD xD u2, .bin .add xP xP u4, .const u4 2, .bin .add xS xS u4]

@[expose] def nat1BodyCode : List (RAMInstr numRegs) := nat1StepPreCode ++ rdCode ++ nat1PrepCode
@[expose] def nat1Loop (oL : Nat) : List (RAMInstr numRegs) := .branch (.eq u5 u4) (oL + 32) :: nat1BodyCode ++ [.jump oL]

/-- Read `BitCodec.encode (n : Nat)` at `(a, S0)` into `xD = n` (`107` instrs, `0` wide bits). -/
@[expose] def readNatCode (o : Nat) : List (RAMInstr numRegs) :=
  natInitCode ++ nat4Loop (o + 31) ++ nat1PrepCode ++ nat1Loop (o + 73) ++ [.const u4 2, .bin .add xS xS u4]

@[simp] theorem natInitPreCode_length : natInitPreCode.length = 11 := rfl
@[simp] theorem natInitCode_length : natInitCode.length = 31 := rfl
@[simp] theorem nat4StepPreCode_length : nat4StepPreCode.length = 17 := rfl
@[simp] theorem nat4BodyCode_length : nat4BodyCode.length = 37 := rfl
@[simp] theorem nat4Loop_length (oL : Nat) : (nat4Loop oL).length = 39 := rfl
@[simp] theorem nat1PrepCode_length : nat1PrepCode.length = 3 := rfl
@[simp] theorem nat1StepPreCode_length : nat1StepPreCode.length = 8 := rfl
@[simp] theorem nat1BodyCode_length : nat1BodyCode.length = 30 := rfl
@[simp] theorem nat1Loop_length (oL : Nat) : (nat1Loop oL).length = 32 := rfl
@[simp] theorem readNatCode_length (o : Nat) : (readNatCode o).length = 107 := rfl

private theorem mod_pow_step (n j k : Nat) :
    n % 2 ^ j + ((n / 2 ^ j) % 2 ^ k) * 2 ^ j = n % 2 ^ (j + k) := by
  rw [Nat.pow_add]
  have hdiv := Nat.div_add_mod (n % (2 ^ j * 2 ^ k)) (2 ^ j)
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at hdiv; linarith

private theorem and_85_lt_of_rem_lt4 {gv rem : Nat} (hrem : rem < 4)
    (htb : gv.testBit (2 * rem) = false) : gv &&& 85 < 85 := by
  have hle : gv &&& 85 ≤ 85 := Nat.and_le_right
  have hne : gv &&& 85 ≠ 85 := fun heq => by
    have h1 := congrArg (fun x => x.testBit (2 * rem)) heq
    simp only [Nat.testBit_and, htb, Bool.false_and] at h1
    rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 by omega) with rfl | rfl | rfl | rfl <;>
      revert h1 <;> decide
  omega

/-- Invariant of `nat4Loop`: `k` of `K4 = (natToBits n).length / 4` 4-bit steps remaining. -/
@[expose] def Nat4Inv (w dst fp hp0 a S0 n : Nat) (m0 m_init : Nat → Nat) (hp_init : Nat)
    (q0 : Nat) (bs_all : List Bool) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let K4 := (natToBits n).length / 4; let j := 4 * (K4 - k); let S := S0 + 2 * j
  k ≤ K4 ∧ ReadSt w dst fp hp0 a m0 q0 bs_all S c ∧ c.data.mem = m_init ∧ c.data.regs regHp = hp_init ∧
  c.data.regs xD = n % 2 ^ j ∧ c.data.regs xP = j ∧ c.data.regs xE = 85 ∧ c.data.regs xF = 51 ∧
  c.data.regs u3 = rdVal w (m_init (a + S / w)) (m_init (a + S / w + 1)) (S % w) 9 ∧
  c.data.regs u5 = (c.data.regs u3 &&& 85)

/-- Invariant of `nat1Loop`: `k` of `K1 = (natToBits n).length % 4` 1-bit steps remaining. -/
@[expose] def Nat1Inv (w dst fp hp0 a S0 n : Nat) (m0 m_init : Nat → Nat) (hp_init : Nat)
    (q0 : Nat) (bs_all : List Bool) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let L_b := (natToBits n).length; let j := L_b - k; let S := S0 + 2 * j
  k ≤ L_b % 4 ∧ ReadSt w dst fp hp0 a m0 q0 bs_all S c ∧ c.data.mem = m_init ∧ c.data.regs regHp = hp_init ∧
  c.data.regs xD = n % 2 ^ j ∧ c.data.regs xP = j ∧
  c.data.regs u3 = rdVal w (m_init (a + S / w)) (m_init (a + S / w + 1)) (S % w) 9 ∧
  c.data.regs u5 = (c.data.regs u3 &&& 1) ∧ c.data.regs u4 = 0

private theorem natStream_bit {w dst fp hp0 a S0 n j t : Nat} {m0 m_init : Nat → Nat}
    {q0 : Nat} {bs_all : List Bool} {c : RAMCfg numRegs}
    (hw : 16 ≤ w) (hR : ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 2 * j) c) (hm : c.data.mem = m_init)
    (hS_end : S0 + (BitCodec.encode n).length ≤ bs_all.length)
    (hn_eq : ∀ u (hu : u < (BitCodec.encode n).length), bs_all[S0 + u]'(by omega) = (BitCodec.encode n)[u]'hu)
    (ht9 : t < 9) (ht_enc : 2 * j + t < (BitCodec.encode n).length) :
    let S := S0 + 2 * j
    (rdVal w (m_init (a + S / w)) (m_init (a + S / w + 1)) (S % w) 9).testBit t =
      (natBody n ++ [false, false])[2 * j + t]'(by rwa [← encode_nat_eq_natBody]) := by
  intro S; have hw0 : 0 < w := by omega
  rw [rdVal_sb hw0 m_init a (S0 + 2 * j) 9 t (by omega) ht9, ← hm, readSt_sb hw0 hR (by omega),
    getElem_idx_eq bs_all (by omega : S0 + 2 * j + t = S0 + (2 * j + t)), hn_eq (2 * j + t) ht_enc]
  rfl

private theorem natBody_len (n : Nat) : (natBody n).length = 2 * (natToBits n).length := by
  have h := encode_nat_length n; rw [encode_nat_eq_natBody, List.length_append] at h; simpa using h

private theorem natStream_bits_ge4 {w dst fp hp0 a S0 n j : Nat} {m0 m_init : Nat → Nat}
    {q0 : Nat} {bs_all : List Bool} {c : RAMCfg numRegs}
    (hw : 16 ≤ w) (hR : ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 2 * j) c) (hm : c.data.mem = m_init)
    (hS_end : S0 + (BitCodec.encode n).length ≤ bs_all.length)
    (hn_eq : ∀ t (ht : t < (BitCodec.encode n).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode n)[t]'ht)
    (hj4 : j + 4 ≤ (natToBits n).length) :
    let S := S0 + 2 * j; let gv := rdVal w (m_init (a + S / w)) (m_init (a + S / w + 1)) (S % w) 9
    gv &&& 85 = 85 ∧ unspread4 gv = (n / 2 ^ j) % 16 := by
  intro S gv; have henc := encode_nat_length n; have hnb := natBody_len n
  have hstep4 := natBody_step4_ge8 (ge8_of_natToBits_len_ge4 (n := n / 2 ^ j) (by rw [natToBits_length_div_pow2]; omega))
  set chunk := (n / 2 ^ j) % 16; have hclt : chunk < 16 := Nat.mod_lt _ (by norm_num)
  have hmod : gv % 256 = spread4 chunk := mod256_eq_of_testBit (spread4_lt hclt) fun t ht => by
    rw [natStream_bit hw hR hm hS_end hn_eq (by omega) (by omega), List.getElem_append_left (by omega)]
    have hget : (natBody n)[2 * j + t]'(by omega) = ((natBody n).drop (2 * j))[t]'(by rw [List.length_drop]; omega) := by
      simp [List.getElem_drop]
    have hget2 : ((natBody n).drop (2 * j))[t]'(by rw [List.length_drop]; omega) =
        (List.ofFn (fun u : Fin 8 => (spread4 chunk).testBit u.val) ++ natBody (n / 2 ^ j / 16))[t]'(by rw [List.length_append, List.length_ofFn]; omega) := by
      congr 1; exact (natBody_drop j n).trans hstep4
    rw [hget, hget2, List.getElem_append_left (by rw [List.length_ofFn]; exact ht), List.getElem_ofFn]
  exact ⟨by rw [and_85_mod256, hmod, spread4_and_85 hclt], by rw [unspread4_mod256, hmod, unspread4_spread4 hclt]⟩

private theorem natStream_exit4 {w dst fp hp0 a S0 n : Nat} {m0 m_init : Nat → Nat}
    {q0 : Nat} {bs_all : List Bool} {c : RAMCfg numRegs}
    (hw : 16 ≤ w) (hR : ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 2 * (4 * ((natToBits n).length / 4))) c)
    (hm : c.data.mem = m_init) (hS_end : S0 + (BitCodec.encode n).length ≤ bs_all.length)
    (hn_eq : ∀ t (ht : t < (BitCodec.encode n).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode n)[t]'ht) :
    let S := S0 + 2 * (4 * ((natToBits n).length / 4))
    (rdVal w (m_init (a + S / w)) (m_init (a + S / w + 1)) (S % w) 9) &&& 85 < 85 := by
  have henc := encode_nat_length n; have hnb := natBody_len n
  set rem := (natToBits n).length % 4; have hrem : rem < 4 := Nat.mod_lt _ (by norm_num)
  refine and_85_lt_of_rem_lt4 hrem ?_
  rw [natStream_bit hw hR hm hS_end hn_eq (by omega) (by omega), List.getElem_append_right (by omega)]
  simp [show 2 * (4 * ((natToBits n).length / 4)) + 2 * rem - (natBody n).length = 0 by omega]

private theorem natStream_bits_ge1 {w dst fp hp0 a S0 n j : Nat} {m0 m_init : Nat → Nat}
    {q0 : Nat} {bs_all : List Bool} {c : RAMCfg numRegs}
    (hw : 16 ≤ w) (hR : ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 2 * j) c) (hm : c.data.mem = m_init)
    (hS_end : S0 + (BitCodec.encode n).length ≤ bs_all.length)
    (hn_eq : ∀ t (ht : t < (BitCodec.encode n).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode n)[t]'ht)
    (hj1 : j < (natToBits n).length) :
    let S := S0 + 2 * j; let gv := rdVal w (m_init (a + S / w)) (m_init (a + S / w + 1)) (S % w) 9
    gv &&& 1 = 1 ∧ ((gv >>> 1) &&& 1) = (n / 2 ^ j) % 2 := by
  intro S gv; have henc := encode_nat_length n; have hnb := natBody_len n
  have hstep1 := natBody_step1 (InlineGhostState.div_pow2_pos j n hj1)
  have hbit (r : Nat) (hr : r < 2) : gv.testBit r = ([true, (n / 2 ^ j).testBit 0] ++ natBody (n / 2 ^ j / 2))[r]'(by simp; omega) := by
    rw [natStream_bit hw hR hm hS_end hn_eq (by omega) (by omega), List.getElem_append_left (by omega)]
    have hget : (natBody n)[2 * j + r]'(by omega) = ((natBody n).drop (2 * j))[r]'(by rw [List.length_drop]; omega) := by
      simp [List.getElem_drop]
    rw [hget]; simp only [natBody_drop, hstep1]
  refine ⟨by rw [and_one_of_testBit, hbit 0 (by omega)]; rfl, ?_⟩
  rw [and_one_of_testBit, Nat.testBit_shiftRight, show 1 + 0 = 1 from rfl, hbit 1 (by omega)]
  simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with hm2 | hm2 <;> simp [hm2]

private theorem natStream_exit1 {w dst fp hp0 a S0 n : Nat} {m0 m_init : Nat → Nat}
    {q0 : Nat} {bs_all : List Bool} {c : RAMCfg numRegs}
    (hw : 16 ≤ w) (hR : ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 2 * (natToBits n).length) c)
    (hm : c.data.mem = m_init) (hS_end : S0 + (BitCodec.encode n).length ≤ bs_all.length)
    (hn_eq : ∀ t (ht : t < (BitCodec.encode n).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode n)[t]'ht) :
    let S := S0 + 2 * (natToBits n).length
    (rdVal w (m_init (a + S / w)) (m_init (a + S / w + 1)) (S % w) 9) &&& 1 = 0 := by
  intro S; have henc := encode_nat_length n; have hnb := natBody_len n
  rw [and_one_of_testBit, natStream_bit hw hR hm hS_end hn_eq (by omega) (by omega), List.getElem_append_right (by omega)]
  simp [hnb]

set_option linter.unusedSimpArgs false in
private theorem readNat_det (o dst : Nat) (hb : BlockAt p o (readNatCode o))
    (fp hp0 a S0 n : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hw : 16 ≤ w) (hfn : Fits w n) (hS_end : S0 + (BitCodec.encode n).length ≤ bs_all.length)
    (hn_eq : ∀ t (ht : t < (BitCodec.encode n).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode n)[t]'ht)
    (hfL : Fits w bs_all.length) (hfh0 : Fits w hp0) :
    ∃ g, DetB (spec := spec) w M p o 107 (ReadSt w dst fp hp0 a m0 q0 bs_all S0) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode n).length) c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs xD = n)
      (39 * (bits n / 4) + 135) := by
  have henc_len := encode_nat_length n; have hnb_le_w := natToBits_len_le_of_fits hfn
  have hnb_le_bits := natToBits_length_le n; have hwfit : Fits w w := Nat.lt_two_pow_self
  refine det_param _ (fun c => (c.data.mem, c.data.regs regHp))
    (fun mh c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.mem = mh.1 ∧ c.data.regs regHp = mh.2) _
    (fun c hc => ⟨hc, rfl, rfl⟩) (fun ⟨m_init, hp_init⟩ => ?_)
  by_cases ha_ok : a + wordsFor w bs_all.length ≤ hp0
  swap; · exact det_vac_of fun _ hc => ha_ok hc.1.ahp
  set K4 := (natToBits n).length / 4; set K1 := (natToBits n).length % 4
  -- Shared 20-instr `rdCode ++ [.bin .and u5 u3 xE]` step (`Nat4Inv` postcondition)
  have mkRdAnd85 : ∀ (oR k : Nat) (hbR : BlockAt p oR rdCode) (hbA : BlockAt p (oR + 19) [.bin .and u5 u3 xE]),
      k ≤ K4 → let j := 4 * (K4 - k); let S := S0 + 2 * j
      DetB (spec := spec) w M p oR 20
        (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S c ∧ c.data.mem = m_init ∧ c.data.regs regHp = hp_init ∧
          c.data.regs xD = n % 2 ^ j ∧ c.data.regs xP = j ∧ c.data.regs xE = 85 ∧ c.data.regs xF = 51)
        (fun c => execs [.bin .and u5 u3 xE] (execs rdCode c))
        (fun _ c' => Nat4Inv w dst fp hp0 a S0 n m0 m_init hp_init q0 bs_all k c') 20 := by
    intro oR k hbR hbA hk j S
    have hRd := rd_readSt_det (spec := spec) (M := M) oR dst hbR fp hp0 a S m0 m_init q0 bs_all hw ha_ok (by omega) hfL hfh0
    have hAn := det_rd_noS (spec := spec) (M := M)
      (P := fun c => c.data.mem = m_init ∧ c.data.regs regHp = hp_init ∧ c.data.regs xD = n % 2 ^ j ∧
        c.data.regs xP = j ∧ c.data.regs xE = 85 ∧ c.data.regs xF = 51 ∧
        c.data.regs u3 = rdVal w (m_init (a + S / w)) (m_init (a + S / w + 1)) (S % w) 9)
      (Q := fun _ c' => c'.data.regs regHp = hp_init ∧ c'.data.regs xD = n % 2 ^ j ∧ c'.data.regs xP = j ∧
        c'.data.regs xE = 85 ∧ c'.data.regs xF = 51 ∧
        c'.data.regs u3 = rdVal w (m_init (a + S / w)) (m_init (a + S / w + 1)) (S % w) 9 ∧
        c'.data.regs u5 = (c'.data.regs u3 &&& 85))
      [.bin .and u5 u3 xE] 1 hbA w dst fp hp0 a S S m0 q0 bs_all
      (fun _ _ h => by gsafe [h.2.2.2.2.1]; exact lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num)))
      (fun _ hR _ => by gsimp [hR.s])
      (fun _ _ ⟨_, hh, hD, hP, hE, hF, hu3⟩ => ⟨by gsimp [hh], by gsimp [hD], by gsimp [hP], by gsimp [hE],
        by gsimp [hF], by gsimp [hu3], by gsimp [hE, hu3]⟩)
    exact (DetB.len_eq (len' := 20) (det_seq
      (hRd.mono' (Pre' := fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S c ∧ c.data.mem = m_init ∧ c.data.regs regHp = hp_init ∧
        c.data.regs xD = n % 2 ^ j ∧ c.data.regs xP = j ∧ c.data.regs xE = 85 ∧ c.data.regs xF = 51)
        (Q' := fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧ c'.data.mem = m_init ∧ c'.data.regs regHp = hp_init ∧
          c'.data.regs xD = n % 2 ^ j ∧ c'.data.regs xP = j ∧ c'.data.regs xE = 85 ∧ c'.data.regs xF = 51 ∧
          c'.data.regs u3 = rdVal w (m_init (a + S / w)) (m_init (a + S / w + 1)) (S % w) 9)
        (fun _ h => ⟨h.1, h.2.1⟩)
        (fun _ _ ⟨_, _, hh, hD, hP, hE, hF⟩ ⟨hR, hm, hk1, hu3⟩ =>
          ⟨hR, hm, (hk1 regHp (by decide)).trans hh, (hk1 xD (by decide)).trans hD, (hk1 xP (by decide)).trans hP,
           (hk1 xE (by decide)).trans hE, (hk1 xF (by decide)).trans hF, hu3⟩) le_rfl)
      hAn (fun _ _ _ h => h)) rfl).mono' (fun _ h => h)
      (fun _ _ _ ⟨⟨_, hm1, _⟩, hR, hm, _, hh, hD, hP, hE, hF, hu3, hu5⟩ => ⟨hk, hR, hm.trans hm1, hh, hD, hP, hE, hF, hu3, hu5⟩) le_rfl
  -- Shared `nat1PrepCode` helper
  have mkPrep1 : ∀ (oP : Nat) (hbP : BlockAt p oP nat1PrepCode) (S : Nat),
      DetB (spec := spec) w M p oP 3 (ReadSt w dst fp hp0 a m0 q0 bs_all S) (execs nat1PrepCode)
        (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧ c'.data.mem = c.data.mem ∧
          c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs u5 = (c.data.regs u3 &&& 1) ∧ c'.data.regs u4 = 0 ∧
          ∀ i : Fin numRegs, i ≠ u4 → i ≠ u5 → c'.data.regs i = c.data.regs i) 3 := fun oP hbP S =>
    (det_rd_noS (spec := spec) (M := M) (P := fun _ => True)
      (Q := fun c c' => c'.data.regs u5 = (c.data.regs u3 &&& 1) ∧ c'.data.regs u4 = 0 ∧
        ∀ i : Fin numRegs, i ≠ u4 → i ≠ u5 → c'.data.regs i = c.data.regs i)
      nat1PrepCode 3 hbP w dst fp hp0 a S S m0 q0 bs_all
      (fun _ _ _ => by gsafe [nat1PrepCode]; exact ⟨fits_two_pow_le hw (by norm_num),
        lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num)), fits_two_pow_le hw (by norm_num)⟩)
      (fun _ hR _ => by gsimp [nat1PrepCode, hR.s])
      (fun _ _ _ => ⟨by gsimp [nat1PrepCode], by gsimp [nat1PrepCode], fun i h4 h5 => by gsimp [nat1PrepCode, h4, h5]⟩)).mono'
      (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h) le_rfl
  -- Step 1: `natInitCode` (`31` instrs)
  have hbInit := hb.left.left.left.left
  have hIP : DetB (spec := spec) w M p o 11
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.mem = m_init ∧ c.data.regs regHp = hp_init)
      (execs natInitPreCode)
      (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c' ∧ c'.data.mem = m_init ∧ c'.data.regs regHp = hp_init ∧
        c'.data.regs xD = 0 ∧ c'.data.regs xP = 0 ∧ c'.data.regs xE = 85 ∧ c'.data.regs xF = 51) 11 :=
    (det_rd_noS (spec := spec) (M := M) (P := fun c => c.data.mem = m_init ∧ c.data.regs regHp = hp_init)
      (Q := fun _ c' => c'.data.regs xD = 0 ∧ c'.data.regs xP = 0 ∧ c'.data.regs xE = 85 ∧ c'.data.regs xF = 51)
      natInitPreCode 11 hbInit.left.left w dst fp hp0 a S0 S0 m0 q0 bs_all
      (fun _ _ _ => by gsafe [natInitPreCode]; exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num),
        fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num),
        fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num),
        fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num)⟩)
      (fun _ hR _ => by gsimp [natInitPreCode, hR.s])
      (fun _ _ _ => ⟨by gsimp [natInitPreCode], by gsimp [natInitPreCode], by gsimp [natInitPreCode], by gsimp [natInitPreCode]⟩)).mono'
      (fun _ h => h) (fun _ _ ⟨_, hm, hh⟩ ⟨hR, hm', hh', hD, hP, hE, hF⟩ => ⟨hR, hm'.trans hm, hh'.trans hh, hD, hP, hE, hF⟩) le_rfl
  have hgI := det_chain hIP (det_pre (mkRdAnd85 (o + 11) K4 (by simpa [natInitCode] using hbInit.left.right)
    (by simpa [natInitCode, Nat.add_assoc] using hbInit.right) le_rfl) (by intro _ h; simp [Nat.sub_self, Nat.mod_one]; exact h)) (ltot := 31)
  -- Step 2: `nat4Loop`
  let oL4 := o + 31
  obtain ⟨hbr4, hj4, hbody4⟩ := blockAt_while_parts (lb := 37) (by simpa [readNatCode, nat4Loop, Nat.add_assoc] using hb.left.left.left.right) rfl
  have hB4 : ∀ k, ∃ gB, DetB (spec := spec) w M p (oL4 + 1) 37
      (Nat4Inv w dst fp hp0 a S0 n m0 m_init hp_init q0 bs_all (k + 1)) gB
      (fun _ c' => Nat4Inv w dst fp hp0 a S0 n m0 m_init hp_init q0 bs_all k c') 37 := by
    intro k; by_cases hk : k + 1 ≤ K4
    swap; · exact det_vac_of fun _ hc => hk hc.1
    set j := 4 * (K4 - (k + 1)); set S := S0 + 2 * j
    set gv := rdVal w (m_init (a + S / w)) (m_init (a + S / w + 1)) (S % w) 9
    have hj4_le : j + 4 ≤ (natToBits n).length := by omega
    have hadd_mod : n % 2 ^ j + ((n / 2 ^ j) % 16) * 2 ^ j = n % 2 ^ (j + 4) := mod_pow_step n j 4
    have hshl_eq : unspread4 gv <<< j = unspread4 gv * 2 ^ j := Nat.shiftLeft_eq _ _
    have hStepPre : DetB (spec := spec) w M p (oL4 + 1) 17
        (Nat4Inv w dst fp hp0 a S0 n m0 m_init hp_init q0 bs_all (k + 1)) (execs nat4StepPreCode)
        (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S + 8) c' ∧ c'.data.mem = m_init ∧ c'.data.regs regHp = hp_init ∧
          c'.data.regs xD = n % 2 ^ (j + 4) ∧ c'.data.regs xP = j + 4 ∧ c'.data.regs xE = 85 ∧ c'.data.regs xF = 51) 17 :=
      (det_rd_noS (spec := spec) (M := M)
        (P := fun c => c.data.mem = m_init ∧ c.data.regs regHp = hp_init ∧ c.data.regs xD = n % 2 ^ j ∧
          c.data.regs xP = j ∧ c.data.regs xE = 85 ∧ c.data.regs xF = 51 ∧ c.data.regs u3 = gv)
        (Q := fun _ c' => c'.data.regs xD = n % 2 ^ (j + 4) ∧ c'.data.regs xP = j + 4 ∧ c'.data.regs xE = 85 ∧ c'.data.regs xF = 51)
        nat4StepPreCode 17 hbody4.left.left w dst fp hp0 a S (S + 8) m0 q0 bs_all
        (fun _ hR ⟨hm, _, hD, hP, hE, hF, hu3⟩ => by
          have hck := (natStream_bits_ge4 hw hR hm hS_end hn_eq hj4_le).2; change unspread4 gv = (n / 2 ^ j) % 16 at hck
          have hle_n : n % 2 ^ j + ((n / 2 ^ j) % 16) * 2 ^ j ≤ n := hadd_mod ▸ Nat.mod_le _ _
          have hf85 : ∀ a, Fits w (a &&& 85) := fun _ => lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num : 85 < 2 ^ 16))
          have hf51 : ∀ a, Fits w (a &&& 51) := fun _ => lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num : 51 < 2 ^ 16))
          gsafe [nat4StepPreCode, hD, hP, hE, hF, hu3, hR.s]
          exact ⟨fits_two_pow_le hw (by norm_num),
            lt_of_le_of_lt (Nat.shiftRight_le _ _) (fits_two_pow_le hw (lt_trans (rdVal_lt _ _ _ 9 (by omega)) (by norm_num))),
            hf85 _, lt_of_le_of_lt (Nat.shiftRight_le _ _) (hf85 _),
            Nat.or_lt_two_pow (hf85 _) (lt_of_le_of_lt (Nat.shiftRight_le _ _) (hf85 _)),
            hf51 _, fits_two_pow_le hw (by norm_num), lt_of_le_of_lt (Nat.shiftRight_le _ _) (hf51 _),
            Nat.or_lt_two_pow (hf51 _) (lt_of_le_of_lt (Nat.shiftRight_le _ _) (hf51 _)),
            fits_two_pow_le hw (by norm_num), lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num)),
            by change Fits w (unspread4 gv <<< j); rw [hshl_eq, hck]; exact fits_mono hfn (by omega),
            by change Fits w (n % 2 ^ j + (unspread4 gv <<< j)); rw [hshl_eq, hck]; exact fits_mono hfn hle_n,
            fits_two_pow_le hw (by norm_num), fits_mono hwfit (by omega),
            fits_two_pow_le hw (by norm_num), fits_mono hfL (by omega)⟩)
        (fun _ hR _ => by gsimp [nat4StepPreCode, hR.s])
        (fun _ hR ⟨hm, _, hD, hP, hE, hF, hu3⟩ =>
          have hck := (natStream_bits_ge4 hw hR hm hS_end hn_eq hj4_le).2
          ⟨by gsimp [nat4StepPreCode, hD, hP, hE, hF, hu3]; change n % 2 ^ j + (unspread4 gv <<< j) = _; rw [hshl_eq, hck, hadd_mod],
           by gsimp [nat4StepPreCode, hP], by gsimp [nat4StepPreCode, hE], by gsimp [nat4StepPreCode, hF]⟩)).mono'
        (fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩)
        (fun _ _ ⟨_, _, hm, hh, _⟩ ⟨hR, hm', hh', hD, hP, hE, hF⟩ => ⟨hR, hm'.trans hm, hh'.trans hh, hD, hP, hE, hF⟩) le_rfl
    have hRdA := mkRdAnd85 (oL4 + 18) k (by simpa [nat4BodyCode, Nat.add_assoc] using hbody4.left.right)
      (by simpa [nat4BodyCode, nat4StepPreCode, Nat.add_assoc] using hbody4.right) (by omega)
    exact ⟨_, det_chain hStepPre (det_pre hRdA (by rw [show 4 * (K4 - k) = j + 4 by omega, show S0 + 2 * (j + 4) = S + 8 by omega]; exact fun _ h => h)) (ltot := 37)⟩
  obtain ⟨gL4, hgL4⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.lt u5 xE)
    (Nat4Inv w dst fp hp0 a S0 n m0 m_init hp_init q0 bs_all) (fun _ => 37) hbr4 hj4
    (fun _ _ pc' hI => ⟨hI.1, readSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ _ ⟨_, hR, hm, _, _, _, hE, _, hu3, hu5⟩ => by
      simp only [Nat.sub_zero] at hR hu3; simp [condHolds, hu5, hu3, hE, natStream_exit4 hw hR hm hS_end hn_eq])
    (fun k _ _ ⟨hk, hR, hm, _, _, _, hE, _, hu3, hu5⟩ => by
      simp [condHolds, hu5, hu3, hE, (natStream_bits_ge4 hw hR hm hS_end hn_eq (by omega)).1]) hB4 K4
  -- Step 3: `nat1PrepCode` (`Nat4Inv 0` → `Nat1Inv K1`)
  have hPrep1 : DetB (spec := spec) w M p (o + 70) 3
      (Nat4Inv w dst fp hp0 a S0 n m0 m_init hp_init q0 bs_all 0) (execs nat1PrepCode)
      (fun _ c' => Nat1Inv w dst fp hp0 a S0 n m0 m_init hp_init q0 bs_all K1 c') 3 :=
    (mkPrep1 (o + 70) (by simpa [readNatCode, Nat.add_assoc] using hb.left.left.right) (S0 + 2 * (4 * (K4 - 0)))).mono'
      (fun _ h => h.2.1) (fun _ _ ⟨_, _, hm, hh, hD, hP, _, _, hu3, _⟩ ⟨hR, hm', hh', hu5, hu4, hk⟩ =>
        have hj_eq : 4 * (K4 - 0) = (natToBits n).length - K1 := by omega
        ⟨le_rfl, hj_eq ▸ hR, hm'.trans hm, hh'.trans hh, (hk xD (by decide) (by decide)).trans (hj_eq ▸ hD),
         (hk xP (by decide) (by decide)).trans (hj_eq ▸ hP), (hk u3 (by decide) (by decide)).trans (hj_eq ▸ hu3),
         by rw [hu5, hk u3 (by decide) (by decide)], hu4⟩) le_rfl
  -- Step 4: `nat1Loop` (`Nat1Inv K1` → `Nat1Inv 0`)
  let oL1 := o + 73
  obtain ⟨hbr1, hj1, hbody1⟩ := blockAt_while_parts (lb := 30) (by simpa [readNatCode, nat1Loop, Nat.add_assoc] using hb.left.right) rfl
  have hB1 : ∀ k, ∃ gB, DetB (spec := spec) w M p (oL1 + 1) 30
      (Nat1Inv w dst fp hp0 a S0 n m0 m_init hp_init q0 bs_all (k + 1)) gB
      (fun _ c' => Nat1Inv w dst fp hp0 a S0 n m0 m_init hp_init q0 bs_all k c') 30 := by
    intro k; by_cases hk : k + 1 ≤ K1
    swap; · exact det_vac_of fun _ hc => hk hc.1
    set j := (natToBits n).length - (k + 1); set S := S0 + 2 * j
    set gv := rdVal w (m_init (a + S / w)) (m_init (a + S / w + 1)) (S % w) 9
    have hj1_lt : j < (natToBits n).length := by omega
    have hadd_mod1 : n % 2 ^ j + ((n / 2 ^ j) % 2) * 2 ^ j = n % 2 ^ (j + 1) := by simpa only [pow_one] using mod_pow_step n j 1
    have hshl1 : ((gv >>> 1) &&& 1) <<< j = ((gv >>> 1) &&& 1) * 2 ^ j := Nat.shiftLeft_eq _ _
    have hStep1 : DetB (spec := spec) w M p (oL1 + 1) 8
        (Nat1Inv w dst fp hp0 a S0 n m0 m_init hp_init q0 bs_all (k + 1)) (execs nat1StepPreCode)
        (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S + 2) c' ∧ c'.data.mem = m_init ∧ c'.data.regs regHp = hp_init ∧
          c'.data.regs xD = n % 2 ^ (j + 1) ∧ c'.data.regs xP = j + 1) 8 :=
      (det_rd_noS (spec := spec) (M := M)
        (P := fun c => c.data.mem = m_init ∧ c.data.regs regHp = hp_init ∧ c.data.regs xD = n % 2 ^ j ∧
          c.data.regs xP = j ∧ c.data.regs u3 = gv)
        (Q := fun _ c' => c'.data.regs xD = n % 2 ^ (j + 1) ∧ c'.data.regs xP = j + 1)
        nat1StepPreCode 8 hbody1.left.left w dst fp hp0 a S (S + 2) m0 q0 bs_all
        (fun _ hR ⟨hm, _, hD, hP, hu3⟩ => by
          have hb1 := (natStream_bits_ge1 hw hR hm hS_end hn_eq hj1_lt).2; change (gv >>> 1) &&& 1 = (n / 2 ^ j) % 2 at hb1
          have hle_n : n % 2 ^ j + ((n / 2 ^ j) % 2) * 2 ^ j ≤ n := hadd_mod1 ▸ Nat.mod_le _ _
          gsafe [nat1StepPreCode, hD, hP, hu3, hR.s]
          exact ⟨fits_two_pow_le hw (by norm_num),
            lt_of_le_of_lt (Nat.shiftRight_le _ _) (fits_two_pow_le hw (lt_trans (rdVal_lt _ _ _ 9 (by omega)) (by norm_num))),
            lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num)),
            by rw [hshl1, hb1]; exact fits_mono hfn (by omega),
            by rw [hshl1, hb1]; exact fits_mono hfn hle_n,
            fits_mono hwfit (by omega), fits_two_pow_le hw (by norm_num), fits_mono hfL (by omega)⟩)
        (fun _ hR _ => by gsimp [nat1StepPreCode, hR.s])
        (fun _ hR ⟨hm, _, hD, hP, hu3⟩ =>
          have hb1 := (natStream_bits_ge1 hw hR hm hS_end hn_eq hj1_lt).2
          ⟨by gsimp [nat1StepPreCode, hD, hP, hu3]; change n % 2 ^ j + (((gv >>> 1) &&& 1) <<< j) = _
              rw [hshl1, hb1, hadd_mod1],
           by gsimp [nat1StepPreCode, hP]⟩)).mono'
        (fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
        (fun _ _ ⟨_, _, hm, hh, _⟩ ⟨hR, hm', hh', hD, hP⟩ => ⟨hR, hm'.trans hm, hh'.trans hh, hD, hP⟩) le_rfl
    have hRd1 := (rd_readSt_det (spec := spec) (M := M) (oL1 + 9) dst
      (by simpa [nat1BodyCode, Nat.add_assoc] using hbody1.left.right) fp hp0 a (S + 2) m0 m_init q0 bs_all hw ha_ok (by omega) hfL hfh0).mono'
      (Pre' := fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S + 2) c ∧ c.data.mem = m_init ∧ c.data.regs regHp = hp_init ∧
        c.data.regs xD = n % 2 ^ (j + 1) ∧ c.data.regs xP = j + 1)
      (Q' := fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S + 2) c' ∧ c'.data.mem = m_init ∧ c'.data.regs regHp = hp_init ∧
        c'.data.regs xD = n % 2 ^ (j + 1) ∧ c'.data.regs xP = j + 1 ∧
        c'.data.regs u3 = rdVal w (m_init (a + (S + 2) / w)) (m_init (a + (S + 2) / w + 1)) ((S + 2) % w) 9)
      (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ ⟨_, _, hh, hD, hP⟩ ⟨hR, hm, hk1, hu3⟩ =>
        ⟨hR, hm, (hk1 regHp (by decide)).trans hh, (hk1 xD (by decide)).trans hD, (hk1 xP (by decide)).trans hP, hu3⟩) le_rfl
    have hP1' := (mkPrep1 (oL1 + 28) (by simpa [nat1BodyCode, nat1StepPreCode, Nat.add_assoc] using hbody1.right) (S + 2)).mono'
      (Pre' := fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S + 2) c ∧ c.data.mem = m_init ∧ c.data.regs regHp = hp_init ∧
        c.data.regs xD = n % 2 ^ (j + 1) ∧ c.data.regs xP = j + 1 ∧
        c.data.regs u3 = rdVal w (m_init (a + (S + 2) / w)) (m_init (a + (S + 2) / w + 1)) ((S + 2) % w) 9)
      (Q' := fun _ c' => Nat1Inv w dst fp hp0 a S0 n m0 m_init hp_init q0 bs_all k c')
      (fun _ h => h.1) (fun _ _ ⟨_, hm, hh, hD, hP, hu3⟩ ⟨hR, hm', hh', hu5, hu4, hk2⟩ =>
        have hj_next : (natToBits n).length - k = j + 1 := by omega
        have hS_next : S0 + 2 * ((natToBits n).length - k) = S + 2 := by omega
        ⟨by omega, hS_next ▸ hR, hm'.trans hm, hh'.trans hh, (hk2 xD (by decide) (by decide)).trans (hj_next ▸ hD),
         (hk2 xP (by decide) (by decide)).trans (hj_next ▸ hP), (hk2 u3 (by decide) (by decide)).trans (hS_next ▸ hu3),
         by rw [hu5, hk2 u3 (by decide) (by decide)], hu4⟩) le_rfl
    exact ⟨_, det_chain (det_chain hStep1 hRd1 (ltot := 27)) hP1' (ltot := 30)⟩
  obtain ⟨gL1, hgL1⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.eq u5 u4)
    (Nat1Inv w dst fp hp0 a S0 n m0 m_init hp_init q0 bs_all) (fun _ => 30) hbr1 hj1
    (fun _ _ pc' hI => ⟨hI.1, readSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ _ ⟨_, hR, hm, _, _, _, hu3, hu5, hu4⟩ => by
      simp only [Nat.sub_zero] at hR hu3; simp [condHolds, hu5, hu3, hu4, natStream_exit1 hw hR hm hS_end hn_eq])
    (fun k _ _ ⟨hk, hR, hm, _, _, _, hu3, hu5, hu4⟩ => by
      simp [condHolds, hu5, hu3, hu4, (natStream_bits_ge1 hw hR hm hS_end hn_eq (by omega)).1]) hB1 K1
  -- Step 5: `[.const u4 2, .bin .add xS xS u4]`
  have hPost : DetB (spec := spec) w M p (o + 105) 2
      (Nat1Inv w dst fp hp0 a S0 n m0 m_init hp_init q0 bs_all 0) (execs [.const u4 2, .bin .add xS xS u4])
      (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode n).length) c' ∧
        c'.data.mem = m_init ∧ c'.data.regs regHp = hp_init ∧ c'.data.regs xD = n) 2 :=
    (det_rd_noS (spec := spec) (M := M) (P := fun c => c.data.mem = m_init ∧ c.data.regs regHp = hp_init ∧ c.data.regs xD = n)
      (Q := fun _ c' => c'.data.regs xD = n) [.const u4 2, .bin .add xS xS u4] 2
      (by simpa [readNatCode, Nat.add_assoc] using hb.right)
      w dst fp hp0 a (S0 + 2 * (natToBits n).length) (S0 + (BitCodec.encode n).length) m0 q0 bs_all
      (fun _ hR _ => by gsafe [hR.s]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfL (by omega)⟩)
      (fun _ hR _ => by gsimp [hR.s]; omega) (fun _ _ ⟨_, _, hD⟩ => by gsimp [hD])).mono'
      (fun _ h => ⟨by simpa [Nat.sub_zero] using h.2.1, h.2.2.1, h.2.2.2.1,
        by have := h.2.2.2.2.1; rw [Nat.sub_zero, Nat.mod_eq_of_lt (natToBits_lt_pow n)] at this; exact this⟩)
      (fun _ _ ⟨_, _, hm, hh, _⟩ ⟨hR, hm', hh', hD⟩ => ⟨hR, hm'.trans hm, hh'.trans hh, hD⟩) le_rfl
  have hK1 : K1 < 4 := Nat.mod_lt _ (by norm_num)
  have hK4 : K4 ≤ bits n / 4 := by omega
  have hAll := det_chain_le (det_chain (det_chain (det_chain hgI hgL4 (ltot := 70)) hPrep1 (ltot := 73)) hgL1 (ltot := 105))
    hPost (ltot := 107) (ttot := 39 * (bits n / 4) + 135) (ht := by rw [loopTimeVar_const, loopTimeVar_const]; omega)
  exact ⟨_, hAll.mono' (fun _ h => h)
    (fun _ _ ⟨_, hm, hh⟩ ⟨hR', hm', hh', hD'⟩ _ => ⟨hR', hm'.trans hm.symm, hh'.trans hh.symm, hD'⟩) le_rfl⟩

end ReadNat

/-! ## 6. Fixed-size stages (`isB`, `ver`, `locId`, `remId?`, `rk`, `prevCtr`, `sc?`, `pend`, `pqSt`, `ep`) -/

section SplitStagesFixed

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem wordsFor_32_le {w : Nat} (hw : 16 ≤ w) : wordsFor w 32 ≤ 2 := by
  rw [wordsFor_eq (by omega) (by norm_num)]; norm_num
  have : 31 / w < 2 := Nat.div_lt_of_lt_mul (by omega); omega

theorem wordsFor_256_le {w : Nat} (hw : 16 ≤ w) : wordsFor w 256 ≤ 16 := by
  rw [wordsFor_eq (by omega) (by norm_num)]; norm_num
  have : 255 / w < 16 := Nat.div_lt_of_lt_mul (by omega); omega

/-- Memory frame preservation of a stage writing spine slot `hp0 + slot`, scratch `hp0 + 22 .. 29`,
and dynamic heap `[h_in, ∞)`. -/
@[expose] def StageMod (hp0 slot h_in : Nat) (m m' : Nat → Nat) : Prop :=
  ∀ x, x < h_in → x ≠ hp0 + slot → (x < hp0 + 22 ∨ hp0 + 30 ≤ x) → m' x = m x

private theorem stageMod_repr {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hp0 slot s h_in h_out : Nat} {m m' : Nat → Nat} {t : Ty S} {v : t.denote}
    (hmod : StageMod hp0 slot h_in m m') (hh_ge : hp0 + 30 ≤ h_in) (hh_le : h_in ≤ h_out)
    (hslot : slot < 22) (hs : s < 22) (hne : s ≠ slot)
    (hR : Repr w enc (hp0 + 30) h_in m t v (m (hp0 + s))) :
    Repr w enc (hp0 + 30) h_out m' t v (m' (hp0 + s)) := by
  rw [hmod (hp0 + s) (by omega) (by omega) (Or.inl (by omega))]
  exact Repr_transfer w enc (fun x hx1 hx2 => hmod x hx2 (by omega) (Or.inr hx1)) hh_le t v _ hR

private theorem readBoolStage_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o dst slot : Nat) (hb : BlockAt p o (readBitToSpineCode dst slot))
    (fp hp0 a S0 : Nat) (b : Bool) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hw : 16 ≤ w) (hslot : slot < 22) (hS_lt : S0 < bs_all.length)
    (hb_eq : bs_all[S0]'hS_lt = b) (hfL : Fits w bs_all.length) (hfh0 : Fits w (hp0 + 30)) :
    ∃ g, DetB (spec := spec) w M p o 30 (ReadSt w dst fp hp0 a m0 q0 bs_all S0) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1) c' ∧ c'.data.regs regHp = c.data.regs regHp ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) (c'.data.regs regHp) c'.data.mem .bool b (c'.data.mem (hp0 + slot)) ∧
        StageMod hp0 slot (c.data.regs regHp) c.data.mem c'.data.mem) 30 := by
  obtain ⟨gB, hgB⟩ := readBitToSpine_det (spec := spec) (M := M) o dst slot hb fp hp0 a m0 q0 bs_all S0 hw (by omega) hS_lt hfL hfh0
  exact ⟨gB, hgB.mono' (fun _ h => h) (fun _ _ _ ⟨hR', hH', hm_slot, hm_other⟩ =>
    ⟨hR', hH', by change _ = if b then 1 else 0; rw [hm_slot, hb_eq], fun x _ hne _ => hm_other x hne⟩) le_rfl⟩

set_option linter.unusedSimpArgs false in
/-- Read a fixed-width `.base b` raw blob (`8 * N = 1 <<< shift` bits) and store its pointer in
`hp0 + slot` (`slot < 30`, `64` instrs, `N * 42 + 23` steps). -/
theorem readRawToSlot_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o shift dst slot N hp_lim : Nat) (b : AtomicSort) (val : (atomicSig ℓ Pt).den b)
    (hb : BlockAt p o (readRawToSpineCode shift dst slot o))
    (fp hp0 a S0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all blob_bs : List Bool)
    (hw : 16 ≤ w) (hslot : slot < 30) (hshift : shift ≤ 8) (h8N : 1 <<< shift = 8 * N)
    (hN_pos : 0 < N) (hval_enc : @sEnc (atomicSig ℓ Pt) _ b val = blob_bs)
    (hblob_len : blob_bs.length = 8 * N) (hS_end : S0 + 8 * N ≤ bs_all.length)
    (hblob_eq : ∀ t (ht : t < 8 * N), blob_bs[t]'(by omega) = bs_all[S0 + t]'(by omega))
    (hfL : Fits w bs_all.length) (hfh : Fits w (hp_lim + 1 + wordsFor w (8 * N) + 1)) :
    ∃ g, DetB (spec := spec) w M p o 64
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 8 * N) c' ∧
        c'.data.regs regHp = c.data.regs regHp + 1 + wordsFor w (8 * N) ∧
        c'.data.mem (hp0 + slot) = c.data.regs regHp ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (c.data.regs regHp) (c'.data.regs regHp) c'.data.mem (.base b) val (c.data.regs regHp) ∧
        ∀ x, x < c.data.regs regHp → x ≠ hp0 + slot → c'.data.mem x = c.data.mem x) (N * 42 + 23) := by
  refine det_param _ (fun c => c.data.regs regHp)
    (fun h c => (ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) ∧ c.data.regs regHp = h) _
    (fun c hc => ⟨hc, rfl⟩) (fun h => ?_)
  by_cases hh_ok : h ≤ hp_lim ∧ fp + dst + 2 ≤ a ∧ a + wordsFor w bs_all.length ≤ hp0 ∧ hp0 + 30 ≤ h
  swap; · exact det_vac_of fun _ ⟨⟨hc, hle⟩, hh⟩ => hh_ok ⟨hh ▸ hle, hc.fpa, hc.ahp, hh ▸ hc.hp⟩
  obtain ⟨hh_lim, hfp_a, ha_hp0, hhp0_h⟩ := hh_ok
  have hf8N : Fits w (8 * N) := by rw [← h8N, Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨gR, hgR⟩ := readRawBlob_det (spec := spec) (M := M) shift o dst hb.left fp hp0 a h S0 N m0 q0 bs_all blob_bs
    hw hshift h8N hN_pos hblob_len hS_end hblob_eq hfL (fits_mono hfh (by omega))
  have hS := storeHp0Off_det (spec := spec) (M := M) (o + 56) dst slot xF (by simpa [readRawToSpineCode] using hb.right)
    fp hp0 a m0 q0 bs_all (S0 + 8 * N) hw hslot (fits_mono hfh (by omega)) (fits_mono hfh (by omega))
  refine ⟨_, (DetB.len_eq (len' := 64) (det_seq (det_pre hgR fun _ h => ⟨h.1.1, h.2⟩) hS (fun _ _ _ h => h.1)) rfl).mono'
    (fun _ h => h) (fun c _ ⟨_, hh⟩ ⟨⟨_, hH1, hxF1, ⟨hm_hdr1, _, hbd1, hunp1⟩, hag1⟩, ⟨hR2, hm2, hH2, _⟩⟩ _ => ?_) (by omega)⟩
  have hH_f : _ = h + 1 + wordsFor w (8 * N) := hH2.trans hH1
  rw [hH1] at hbd1
  refine ⟨hR2, by rw [hH_f, hh], by rw [hm2, Function.update_self, hxF1, hh], ?_,
    fun x hx hne => by rw [hh] at hx; rw [hm2, Function.update_of_ne hne, hag1 x (Nat.zero_le _) hx]⟩
  rw [hh]; refine ⟨by omega, by rw [hval_enc, hblob_len]; exact hf8N,
    by rw [hval_enc, hm2, Function.update_of_ne (by omega : h ≠ hp0 + slot), hm_hdr1], le_rfl,
    by rw [hH_f, hval_enc]; exact hbd1, ?_⟩
  rw [hval_enc]; exact (unpackWords_congr w (h + 1) blob_bs.length fun k _ => by
    rw [hm2, Function.update_of_ne (by omega : h + 1 + k ≠ hp0 + slot)]).trans hunp1

private theorem readRawStage_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o shift dst slot N hp_lim : Nat) (b : AtomicSort) (val : (atomicSig ℓ Pt).den b)
    (hb : BlockAt p o (readRawToSpineCode shift dst slot o))
    (fp hp0 a S0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all blob_bs : List Bool)
    (hw : 16 ≤ w) (hslot : slot < 22) (hshift : shift ≤ 8) (h8N : 1 <<< shift = 8 * N)
    (hN_pos : 0 < N) (hval_enc : @sEnc (atomicSig ℓ Pt) _ b val = blob_bs)
    (hblob_len : blob_bs.length = 8 * N) (hS_end : S0 + 8 * N ≤ bs_all.length)
    (hblob_eq : ∀ t (ht : t < 8 * N), blob_bs[t]'(by omega) = bs_all[S0 + t]'(by omega))
    (hfL : Fits w bs_all.length) (hfh : Fits w (hp_lim + 1 + wordsFor w (8 * N) + 1)) :
    ∃ g, DetB (spec := spec) w M p o 64
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 8 * N) c' ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + (1 + wordsFor w (8 * N)) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) (c'.data.regs regHp) c'.data.mem (.base b) val (c'.data.mem (hp0 + slot)) ∧
        StageMod hp0 slot (c.data.regs regHp) c.data.mem c'.data.mem) (N * 42 + 23) := by
  obtain ⟨gR, hgR⟩ := readRawToSlot_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt)
    o shift dst slot N hp_lim b val hb fp hp0 a S0 m0 q0 bs_all blob_bs hw (by omega) hshift h8N hN_pos hval_enc hblob_len hS_end hblob_eq hfL hfh
  exact ⟨gR, hgR.mono' (fun _ h => h) (fun _ _ ⟨hR0, _⟩ ⟨hR', hH', hm_slot, hRepr_h, hkeep⟩ =>
    ⟨hR', by omega, by omega, hm_slot ▸ Repr_mono_hb (S := atomicSig ℓ Pt) hR0.hp (.base b) val _ hRepr_h,
     fun x hx hne _ => hkeep x hx hne⟩) le_rfl⟩

set_option linter.unusedSimpArgs false in
private theorem readOptStage_det {ℓ : Nat} {Pt : Type} [BitCodec Pt] {α : Type} [BitCodec α]
    (o dst hp_lim le slot d_hp tSome tTot : Nat) (someCode : List (RAMInstr numRegs)) (hlen_some : someCode.length = le)
    (hb : BlockAt p o (readBitCode ++ [.const u4 0] ++
      (.branch (.eq u3 u4) (o + (le + 25)) :: someCode ++ .jump (o + (le + 26)) :: [.const u3 0]) ++
      storeHp0OffCode dst u3 slot))
    (fp hp0 a S0 : Nat) (opt : Option α) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hw : 16 ≤ w) (hslot : slot < 30) (ht : 34 + tSome ≤ tTot)
    (hS_end : S0 + (BitCodec.encode opt).length ≤ bs_all.length)
    (hopt_eq : ∀ t (ht : t < (BitCodec.encode opt).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode opt)[t]'ht)
    (hfL : Fits w bs_all.length) (hfh0 : Fits w (hp_lim + 1))
    (ty : Ty (atomicSig ℓ Pt)) (fval : α → ty.denote)
    (hb_fn : Nat → Nat) (hhb_ge : ∀ h_in, hp0 + 30 ≤ h_in → hp0 + slot < hb_fn h_in)
    (Frame : Nat → (Nat → Nat) → (Nat → Nat) → Prop)
    (hFrame_upd : ∀ h_in m_in m v, hp0 + 30 ≤ h_in → Frame h_in m_in m → Frame h_in m_in (Function.update m (hp0 + slot) v))
    (hFrame_refl : ∀ h_in m_in, Frame h_in m_in m_in)
    (hSome : ∀ (x : α) (m_in : Nat → Nat) (h_in : Nat),
      h_in ≤ hp_lim → fp + dst + 2 ≤ a → a + wordsFor w bs_all.length ≤ hp0 → hp0 + 30 ≤ h_in →
      (hopt : opt = some x) → BlockAt p (o + 24) someCode →
      (∀ t (ht : t < (BitCodec.encode x).length),
        bs_all[S0 + 1 + t]'(by
          have : (BitCodec.encode opt).length = (BitCodec.encode x).length + 1 := by rw [hopt]; change (true :: BitCodec.encode x).length = _; simp
          omega) = (BitCodec.encode x)[t]'ht) →
      ∃ gS, DetB (spec := spec) w M p (o + 24) le
        (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1) c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in) gS
        (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1 + (BitCodec.encode x).length) c' ∧
          h_in ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ h_in + d_hp ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) (hb_fn h_in) (c'.data.regs regHp) c'.data.mem (.opt ty) (some (fval x)) (c'.data.regs u3) ∧
          Frame h_in m_in c'.data.mem) tSome) :
    ∃ g, DetB (spec := spec) w M p o (le + 34)
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode opt).length) c' ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + d_hp ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (hb_fn (c.data.regs regHp)) (c'.data.regs regHp) c'.data.mem
          (.opt ty) (opt.map fval) (c'.data.mem (hp0 + slot)) ∧ Frame (c.data.regs regHp) c.data.mem c'.data.mem) tTot := by
  have hbIte : BlockAt p (o + 23) (.branch (.eq u3 u4) ((o + 23) + le + 2) :: someCode ++
      .jump ((o + 23) + (le + 2 + 1)) :: [.const u3 0]) := by
    simpa only [List.length_append, List.length_cons, List.length_nil, readBitCode_length,
      show o + (le + 25) = (o + 23) + le + 2 by omega, show o + (le + 26) = (o + 23) + (le + 2 + 1) by omega, Nat.add_assoc] using hb.left.right
  obtain ⟨hbr, hj, hbSome, hbNone⟩ := blockAt_ite_parts (lt := 1) hbIte hlen_some
  have hbSt : BlockAt p (o + (le + 26)) (storeHp0OffCode dst u3 slot) := by
    simpa only [List.length_append, List.length_cons, List.length_nil, readBitCode_length, hlen_some,
      show o + (22 + 1 + (le + 1 + 2)) = o + (le + 26) by omega] using hb.right
  refine det_param_readSt_lim (fun m_in h_in hh_lim hfp_a ha_hp0 hhp0_h => ?_)
  have hS0_lt : S0 < bs_all.length := by
    cases opt with
    | none => change S0 + 1 ≤ bs_all.length at hS_end; omega
    | some x => change S0 + (true :: BitCodec.encode x).length ≤ bs_all.length at hS_end; rw [List.length_cons] at hS_end; omega
  obtain ⟨gBit, hgBit⟩ := readBit_det (spec := spec) (M := M) o dst hb.left.left.left fp hp0 a m0 q0 bs_all S0 hw hS0_lt hfL (fits_mono hfh0 (by omega))
  have hC0 := det_rd_noS (spec := spec) (M := M) (P := fun c => c.data.mem = m_in ∧ c.data.regs regHp = h_in ∧
      c.data.regs u3 = (if bs_all[S0]'hS0_lt then 1 else 0))
    (Q := fun _ c' => c'.data.regs u3 = (if bs_all[S0]'hS0_lt then 1 else 0) ∧ c'.data.regs u4 = 0)
    [.const u4 0] 1 (by simpa only [readBitCode_length] using hb.left.left.right) w dst fp hp0 a (S0 + 1) (S0 + 1) m0 q0 bs_all
    (fun _ _ _ => ⟨fits_two_pow_le hw (by norm_num), trivial⟩) (fun _ hR _ => by gsimp [hR.s])
    (fun _ _ ⟨_, _, hu3⟩ => ⟨by gsimp [hu3], by gsimp []⟩)
  have hHead : DetB (spec := spec) w M p o 23
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in) _
      (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1) c' ∧ c'.data.mem = m_in ∧ c'.data.regs regHp = h_in ∧
        c'.data.regs u3 = (if bs_all[S0]'hS0_lt then 1 else 0) ∧ c'.data.regs u4 = 0) 23 :=
    (DetB.len_eq (len' := 23) (det_seq
      (hgBit.mono' (Pre' := fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in)
        (Q' := fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1) c' ∧ c'.data.mem = m_in ∧ c'.data.regs regHp = h_in ∧
          c'.data.regs u3 = (if bs_all[S0]'hS0_lt then 1 else 0))
        (fun _ h => h.1) (fun _ _ ⟨_, hm, hh⟩ ⟨hR, hm', hu3, hk⟩ => ⟨hR, hm'.trans hm, (hk regHp (by decide) (by decide)).trans hh, hu3⟩) le_rfl)
      hC0 (fun _ _ _ h => h)) rfl).mono' (fun _ h => h)
      (fun _ _ _ ⟨⟨_, hm1, hh1, _⟩, hR, hm', hh', hu3, hu4⟩ => ⟨hR, hm'.trans hm1, hh'.trans hh1, hu3, hu4⟩) le_rfl
  have hStore := storeHp0Off_det (spec := spec) (M := M) (o + (le + 26)) dst slot u3 hbSt fp hp0 a m0 q0 bs_all
    (S0 + (BitCodec.encode opt).length) hw hslot (fits_mono hfh0 (by omega)) (fits_mono hfh0 (by omega))
  cases hopt : opt with
  | none =>
    have hlen_none : (BitCodec.encode opt).length = 1 := by rw [hopt]; rfl
    have hb0 : bs_all[S0]'hS0_lt = false := (hopt_eq 0 (by omega)).trans (by have : BitCodec.encode opt = [false] := (by rw [hopt]; rfl); simp [this])
    have hN : DetB (spec := spec) w M p (o + 23 + le + 2) 1
        (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1) c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in) (execs [.const u3 0])
        (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1) c' ∧ c'.data.mem = m_in ∧ c'.data.regs regHp = h_in ∧ c'.data.regs u3 = 0) 1 :=
      (det_rd_noS (spec := spec) (M := M) (P := fun c => c.data.mem = m_in ∧ c.data.regs regHp = h_in)
        (Q := fun _ c' => c'.data.regs u3 = 0) [.const u3 0] 1 hbNone w dst fp hp0 a (S0 + 1) (S0 + 1) m0 q0 bs_all
        (fun _ _ _ => ⟨fits_two_pow_le hw (by norm_num), trivial⟩) (fun _ hR _ => by gsimp [hR.s])
        (fun _ _ _ => by gsimp [])).mono' (fun _ h => h) (fun _ _ ⟨_, hm, hh⟩ ⟨hR, hm', hh', hu3⟩ => ⟨hR, hm'.trans hm, hh'.trans hh, hu3⟩) le_rfl
    have hIte := det_ite_true (spec := spec) (w := w) (M := M) (p := p) (o := o + 23) (le := le) (lt := 1) (tT := 1) (.eq u3 u4)
      (Pre := fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1) c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in ∧ c.data.regs u3 = 0 ∧ c.data.regs u4 = 0)
      hbr hj hN (fun _ _ ⟨_, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4]) (fun _ _ ⟨hR, hm, hh, _, _⟩ => ⟨readSt_goto _ hR, hm, hh⟩)
    have h12 := det_chain hHead (det_pre hIte (P' := fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1) c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in ∧ c.data.regs u3 = (if bs_all[S0]'hS0_lt then 1 else 0) ∧ c.data.regs u4 = 0) fun _ ⟨hR, hm, hh, hu3, hu4⟩ => ⟨hR, hm, hh, by simpa [hb0] using hu3, hu4⟩) (ltot := le + 26)
    exact ⟨_, (DetB.len_eq (len' := le + 34) (det_seq h12 hStore (fun _ _ _ h => by simpa [hlen_none] using h.1)) (by omega)).mono'
      (fun _ h => h) (fun _ _ ⟨_, hm0, hh0⟩ ⟨⟨_, hm_i, hh_i, hu3_i⟩, ⟨hR_f, hm_f, hH_f, _⟩⟩ =>
        ⟨by rwa [← hopt], by rw [hH_f, hh_i, hh0], by rw [hH_f, hh_i, hh0]; omega,
         by simp only [Option.map_none, Interface.Repr]; rw [hm_f, Function.update_self, hu3_i],
         by rw [hm_f, hm_i, hh0, hm0]; exact hFrame_upd h_in m_in m_in _ hhp0_h (hFrame_refl _ _)⟩) (by omega)⟩
  | some x =>
    have henc_opt : BitCodec.encode opt = true :: BitCodec.encode x := by rw [hopt]; rfl
    have hlen_opt : (BitCodec.encode opt).length = (BitCodec.encode x).length + 1 := by rw [henc_opt]; simp
    have hb0 : bs_all[S0]'hS0_lt = true := (hopt_eq 0 (by omega)).trans (by simp [henc_opt])
    obtain ⟨gS, hgS⟩ := hSome x m_in h_in hh_lim hfp_a ha_hp0 hhp0_h hopt hbSome fun t htx =>
      ((getElem_idx_eq bs_all (by omega : S0 + 1 + t = S0 + (t + 1)) (by omega)).trans (hopt_eq (t + 1) (by omega))).trans (by simp [henc_opt])
    have hIte := (det_ite_false (spec := spec) (w := w) (M := M) (p := p) (o := o + 23) (le := le) (lt := 1) (tE := tSome) (.eq u3 u4)
      (Pre := fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1) c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in ∧ c.data.regs u3 = 1 ∧ c.data.regs u4 = 0)
      hbr hj hgS (fun _ _ ⟨_, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4]) (fun _ _ ⟨hR, hm, hh, _, _⟩ => ⟨readSt_goto _ hR, hm, hh⟩)).mono'
      (Pre' := fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1) c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in ∧ c.data.regs u3 = (if bs_all[S0]'hS0_lt then 1 else 0) ∧ c.data.regs u4 = 0)
      (Q' := fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1 + (BitCodec.encode x).length) c' ∧
        h_in ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ h_in + d_hp ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (hb_fn h_in) (c'.data.regs regHp) c'.data.mem (.opt ty) (some (fval x)) (c'.data.regs u3) ∧
        Frame h_in m_in c'.data.mem)
      (fun _ ⟨hR, hm, hh, hu3, hu4⟩ => ⟨hR, hm, hh, by simpa [hb0] using hu3, hu4⟩)
      (fun _ _ _ ⟨hR, hge, hle, hRepr, hFr⟩ => ⟨readSt_goto _ hR, hge, hle, hRepr, hFr⟩) le_rfl
    have h12 := det_chain hHead hIte (ltot := le + 26)
    refine ⟨_, (DetB.len_eq (len' := le + 34) (det_seq h12 hStore (fun _ _ _ h => by
      simpa [hlen_opt, Nat.add_assoc, Nat.add_comm 1] using h.1)) (by omega)).mono'
      (fun _ h => h) (fun c _ ⟨_, hm0, hh0⟩ ⟨⟨_, hge_i, hle_i, hRepr_i, hFr_i⟩, ⟨hR_f, hm_f, hH_f, _⟩⟩ => ?_) (by omega)⟩
    exact ⟨by rwa [← hopt], by rw [hH_f, hh0]; exact hge_i, by rw [hH_f, hh0]; exact hle_i,
      by simp only [Option.map_some]; rw [hh0, hH_f, hm_f, Function.update_self, ← hm_f]
         exact Repr_stable w (@sEnc (atomicSig ℓ Pt) _)
           (fun z hz1 _ => by have := hhb_ge h_in hhp0_h; rw [hm_f, Function.update_of_ne (by omega)])
           (.opt ty) (some (fval x)) _ hRepr_i,
      by rw [hh0, hm0, hm_f]; exact hFrame_upd h_in m_in _ _ hhp0_h hFr_i⟩

/-! ### Stage 4: `readRemIdStageCode` (`remId? : Option IdentityKey` → `hp0 + 6`, `94` instrs) -/

@[expose] def remIdBoxCode : List (RAMInstr numRegs) :=
  [.store regHp xF, .copy u3 regHp, .const u4 1, .bin .add regHp regHp u4]

@[expose] def remIdSomeBuildCode (oS : Nat) : List (RAMInstr numRegs) :=
  readRawBlobCode 8 oS ++ remIdBoxCode

@[expose] def readRemIdStageCode (dst o : Nat) : List (RAMInstr numRegs) :=
  readBitCode ++ [.const u4 0] ++
    (.branch (.eq u3 u4) (o + 85) :: remIdSomeBuildCode (o + 24) ++ .jump (o + 86) :: [.const u3 0]) ++
    storeHp0OffCode dst u3 6

@[simp] theorem remIdBoxCode_length : remIdBoxCode.length = 4 := rfl
@[simp] theorem remIdSomeBuildCode_length (oS : Nat) : (remIdSomeBuildCode oS).length = 60 := rfl
@[simp] theorem readRemIdStageCode_length (dst o : Nat) : (readRemIdStageCode dst o).length = 94 := rfl

set_option linter.unusedSimpArgs false in
theorem readRemIdStage_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o dst hp_lim : Nat) (hb : BlockAt p o (readRemIdStageCode dst o))
    (fp hp0 a S0 : Nat) (remId? : Option IdentityKey) (m0 : Nat → Nat) (q0 : Nat)
    (bs_all : List Bool) (hw : 16 ≤ w) (hS_end : S0 + (BitCodec.encode remId?).length ≤ bs_all.length)
    (hrem_eq : ∀ t (ht : t < (BitCodec.encode remId?).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode remId?)[t]'ht)
    (hfL : Fits w bs_all.length) (hfh : Fits w (hp_lim + 19)) :
    ∃ g, DetB (spec := spec) w M p o 94
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode remId?).length) c' ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + 18 ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) (c'.data.regs regHp) c'.data.mem (.opt (.base .idKey)) remId? (c'.data.mem (hp0 + 6)) ∧
        StageMod hp0 6 (c.data.regs regHp) c.data.mem c'.data.mem) 1400 := by
  have hwf256 : wordsFor w 256 ≤ 16 := wordsFor_256_le hw
  simpa only [Option.map_id, id_eq] using readOptStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt)
    o dst hp_lim 60 6 18 1363 1400 (remIdSomeBuildCode (o + 24)) rfl hb fp hp0 a S0 remId? m0 q0 bs_all hw (by omega) (by omega)
    hS_end hrem_eq hfL (fits_mono hfh (by omega)) (.base .idKey) id (fun _ => hp0 + 30) (fun _ _ => by omega) (StageMod hp0 6)
    (fun _ _ _ _ _ hF x hx hne hsp => by rw [Function.update_of_ne hne]; exact hF x hx hne hsp) (fun _ _ _ _ _ _ => rfl)
    (fun ik m_in h_in hh_lim hfp_a ha_hp0 hhp0_h hopt hbSome hik_eq => by
      have hlen_ik := encode_identityKey_len ik
      have hlen_opt : (BitCodec.encode remId?).length = 257 := by rw [hopt]; change (true :: BitCodec.encode ik).length = _; simp [hlen_ik]
      obtain ⟨gRaw, hgRaw⟩ := readRawBlob_det (spec := spec) (M := M) 8 (o + 24) dst hbSome.left fp hp0 a h_in (S0 + 1) 32 m0 q0 bs_all
        (BitCodec.encode ik) hw le_rfl (by decide) (by omega) hlen_ik (by omega) (fun t ht => (hik_eq t (by omega)).symm) hfL
        (fits_mono hfh (by simp only [Nat.reduceMul]; omega))
      let h1 := h_in + 1 + wordsFor w 256
      have hBox := det_rd_alloc (spec := spec) (M := M)
        (P := fun c => c.data.regs regHp = h1 ∧ c.data.regs xF = h_in ∧ BlobAt w c.data.mem (hp0 + 30) h1 h_in (BitCodec.encode ik) ∧ AgreeOn 0 h_in m_in c.data.mem)
        (Q := fun _ c' => h_in ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ h_in + 18 ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) (c'.data.regs regHp) c'.data.mem (.opt (.base .idKey)) (some ik) (c'.data.regs u3) ∧
          StageMod hp0 6 h_in m_in c'.data.mem)
        remIdBoxCode 4 (by simpa [remIdSomeBuildCode, Nat.add_assoc] using hbSome.right) w dst fp hp0 a (S0 + 257) m0 q0 bs_all
        (fun _ _ ⟨hH, _⟩ => by gsafe [remIdBoxCode, hH]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh (by omega)⟩)
        (fun _ _ ⟨hH, _⟩ => by gsimp [remIdBoxCode, hH]; omega)
        (fun c _ ⟨hH, hxF, _⟩ x hx => by
          have hm : (execs remIdBoxCode c).data.mem = Function.update c.data.mem h1 h_in := by gsimp [remIdBoxCode, hH, hxF]
          rw [hm]; upd_ne)
        (fun c _ ⟨hH, hxF, hblob, hag⟩ =>
          have hm : (execs remIdBoxCode c).data.mem = Function.update c.data.mem h1 h_in := by gsimp [remIdBoxCode, hH, hxF]
          have hH' : (execs remIdBoxCode c).data.regs regHp = h1 + 1 := by gsimp [remIdBoxCode, hH]
          have hu3 : (execs remIdBoxCode c).data.regs u3 = h1 := by gsimp [remIdBoxCode, hH]
          have hf256 : Fits w (BitCodec.encode ik).length := by rw [hlen_ik]; exact fits_two_pow_le hw (by norm_num)
          have hR_ik := Repr_transfer w (@sEnc (atomicSig ℓ Pt) _)
            (fun x _ hx2 => (by rw [hm]; upd_ne) : AgreeOn (hp0 + 30) h1 c.data.mem (execs remIdBoxCode c).data.mem)
            (by omega : h1 ≤ h1 + 1) (.base .idKey) ik h_in ⟨by omega, hf256, hblob⟩
          ⟨by omega, by omega, by rw [hH', hu3]; exact ⟨by omega, by omega, by omega, by rw [hm, Function.update_self, ← hm]; exact hR_ik⟩,
           fun x hx _ _ => by rw [hm]; upd_ne; exact hag x (Nat.zero_le _) hx⟩)
      have hRaw' := hgRaw.mono' (Pre' := fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1) c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in)
        (Q' := fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 257) c' ∧ c'.data.regs regHp = h1 ∧ c'.data.regs xF = h_in ∧
          BlobAt w c'.data.mem (hp0 + 30) h1 h_in (BitCodec.encode ik) ∧ AgreeOn 0 h_in m_in c'.data.mem)
        (fun _ h => ⟨h.1, h.2.2⟩) (fun _ _ ⟨_, hm, _⟩ ⟨hR, hH, hxF, hbl, hag⟩ =>
          ⟨by simpa [show S0 + 1 + 8 * 32 = S0 + 257 by omega] using hR, by simpa [h1] using hH, hxF,
           by rw [hH] at hbl; simpa [h1] using hbl, hm ▸ hag⟩) le_rfl
      exact ⟨_, (det_chain_le hRaw' hBox (ltot := 60) (ttot := 1363)).mono' (fun _ h => h)
        (fun _ _ _ ⟨hR, hge, hle, hRp, hF⟩ => ⟨by simpa [hlen_ik, Nat.add_assoc] using hR, hge, hle, hRp, hF⟩) le_rfl⟩)

/-! ### Stage 7: `readScStageCode` (`sc? : Option drSenderChainT` → `hp0 + 18`, `322` instrs) -/

@[expose] def scAllocCode : List (RAMInstr numRegs) :=
  [.const u4 1, .copy u1 regHp, .store u1 xD, .bin .add u2 u1 u4, .store u2 xE,
   .bin .add u2 u2 u4, .store u2 xP, .bin .add u5 u2 u4, .store u5 xF,
   .bin .add u5 u5 u4, .store u5 u1, .bin .add u3 u5 u4, .store u3 u2,
   .bin .add u3 u3 u4, .store u3 u5, .bin .add regHp u3 u4]

@[expose] def scLoadScratchCode (dst : Nat) : List (RAMInstr numRegs) :=
  loadHp0OffCode dst xD 24 ++ loadHp0OffCode dst xE 25 ++ loadHp0OffCode dst xP 26

@[expose] def scSomeBuildCode (dst oS : Nat) : List (RAMInstr numRegs) :=
  readRawToSpineCode 8 dst 24 oS ++ readRawToSpineCode 8 dst 25 (oS + 64) ++
  readRawToSpineCode 8 dst 26 (oS + 128) ++ readRawBlobCode 5 (oS + 192) ++
  scLoadScratchCode dst ++ scAllocCode

@[expose] def readScStageCode (dst o : Nat) : List (RAMInstr numRegs) :=
  readBitCode ++ [.const u4 0] ++
    (.branch (.eq u3 u4) (o + 313) :: scSomeBuildCode dst (o + 24) ++ .jump (o + 314) :: [.const u3 0]) ++
    storeHp0OffCode dst u3 18

@[simp] theorem scAllocCode_length : scAllocCode.length = 16 := rfl
@[simp] theorem scLoadScratchCode_length (dst : Nat) : (scLoadScratchCode dst).length = 24 := by simp [scLoadScratchCode]
@[simp] theorem scSomeBuildCode_length (dst oS : Nat) : (scSomeBuildCode dst oS).length = 288 := by simp [scSomeBuildCode]
@[simp] theorem readScStageCode_length (dst o : Nat) : (readScStageCode dst o).length = 322 := by simp [readScStageCode]

@[expose] def evalSenderChain {ℓ : Nat} {Pt : Type} (sc : SenderChain) :
    (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote :=
  ((sc.ratchetKey.publicKey, bytesToKey32 sc.ratchetKey.privateKey.bytes.toList),
   (sc.chainKey.key, sc.chainKey.index))

set_option linter.unusedSimpArgs false in
theorem readScStage_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o dst hp_lim : Nat) (hb : BlockAt p o (readScStageCode dst o))
    (fp hp0 a S0 : Nat) (sc? : Option SenderChain) (m0 : Nat → Nat) (q0 : Nat)
    (bs_all : List Bool) (hw : 16 ≤ w) (hS_end : S0 + (BitCodec.encode sc?).length ≤ bs_all.length)
    (hsc_eq : ∀ t (ht : t < (BitCodec.encode sc?).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode sc?)[t]'ht)
    (hfL : Fits w bs_all.length) (hfh : Fits w (hp_lim + 62)) :
    ∃ g, DetB (spec := spec) w M p o 322
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode sc?).length) c' ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + 61 ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) (c'.data.regs regHp) c'.data.mem
          (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) (sc?.map evalSenderChain) (c'.data.mem (hp0 + 18)) ∧
        StageMod hp0 18 (c.data.regs regHp) c.data.mem c'.data.mem) 4400 := by
  have hwf32 := wordsFor_32_le hw; have hwf256 := wordsFor_256_le hw
  exact readOptStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt)
    o dst hp_lim 288 18 61 4324 4400 (scSomeBuildCode dst (o + 24)) (scSomeBuildCode_length _ _) hb
    fp hp0 a S0 sc? m0 q0 bs_all hw (by omega) (by omega) hS_end hsc_eq hfL (fits_mono hfh (by omega))
    (drSenderChainT (ℓ := ℓ) (Pt := Pt)) evalSenderChain (fun _ => hp0 + 30) (fun _ _ => by omega) (StageMod hp0 18)
    (fun _ _ _ _ _ hF x hx hne hsp => by rw [Function.update_of_ne hne]; exact hF x hx hne hsp) (fun _ _ _ _ _ _ => rfl)
    (fun sc m_in h_in hh_lim hfp_a ha_hp0 hhp0_h hopt hbSome hsc_body0 => by
      set pub := sc.ratchetKey.publicKey; set priv_bv := bytesToKey32 sc.ratchetKey.privateKey.bytes.toList
      set ck := sc.chainKey.key; set idx := sc.chainKey.index
      have henc_sc : BitCodec.encode sc = BitCodec.encode pub ++ BitCodec.encode priv_bv ++ BitCodec.encode ck ++ BitCodec.encode idx := by
        rw [encode_privateKey_eq_bytesToKey32 sc.ratchetKey.privateKey]
        change (BitCodec.encode pub ++ BitCodec.encode sc.ratchetKey.privateKey) ++ (BitCodec.encode ck ++ BitCodec.encode idx) = _
        simp only [List.append_assoc]
      have hl1 := encode_publicKey_len pub; have hl2 := encode_bv_length priv_bv
      have hl3 := encode_bv_length ck; have hl4 := encode_bv_length idx
      have hlen_sc : (BitCodec.encode sc).length = 800 := by rw [henc_sc]; simp [hl1, hl2, hl3, hl4]
      have hlen_opt : (BitCodec.encode sc?).length = 801 := by rw [hopt]; change (true :: BitCodec.encode sc).length = _; simp [hlen_sc]
      have hsc_body : ∀ t (ht : t < 800), bs_all[S0 + 1 + t]'(by omega) =
          (BitCodec.encode pub ++ BitCodec.encode priv_bv ++ BitCodec.encode ck ++ BitCodec.encode idx)[t]'(by simp [hl1, hl2, hl3, hl4]; omega) :=
        fun t ht => (hsc_body0 t (by omega)).trans (by congr 1)
      let oS := o + 24; let w256 := 1 + wordsFor w 256; let w32 := 1 + wordsFor w 32
      let h1 := h_in + w256; let h2 := h1 + w256; let h3 := h2 + w256; let h4 := h3 + w32
      have hd_fp : Fits w (fp + dst) := fits_mono hfh (by omega)
      have hfh0 : Fits w (hp0 + 30) := fits_mono hfh (by omega)
      obtain ⟨g1, hg1⟩ := readRawToSlot_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) oS 8 dst 24 32 h_in .pk pub
        hbSome.left.left.left.left.left fp hp0 a (S0 + 1) m0 q0 bs_all (BitCodec.encode pub) hw (by omega) le_rfl (by decide) (by omega) rfl hl1 (by omega)
        (fun t ht => by symm; rw [hsc_body t (by omega), List.getElem_append_left (by simp [hl1, hl2, hl3]; omega),
          List.getElem_append_left (by simp [hl1, hl2]; omega), List.getElem_append_left (by rw [hl1]; omega)])
        hfL (fits_mono hfh (by simp only [Nat.reduceMul]; omega))
      obtain ⟨g2, hg2⟩ := readRawToSlot_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oS + 64) 8 dst 25 32 h1 .bv256 priv_bv
        (by simpa only [readRawToSpineCode_length] using hbSome.left.left.left.left.right) fp hp0 a (S0 + 257) m0 q0 bs_all
        (BitCodec.encode priv_bv) hw (by omega) le_rfl (by decide) (by omega) rfl hl2 (by omega)
        (fun t ht => by
          symm; have hb' := (getElem_idx_eq bs_all (by omega : S0 + 257 + t = S0 + 1 + (256 + t)) (by omega)).trans (hsc_body (256 + t) (by omega))
          rw [hb', List.getElem_append_left (by simp [hl1, hl2, hl3]; omega), List.getElem_append_left (by simp [hl1, hl2]; omega),
            List.getElem_append_right (by rw [hl1]; omega)]; simp [hl1])
        hfL (fits_mono hfh (by simp only [h1, w256, Nat.reduceMul]; omega))
      obtain ⟨g3, hg3⟩ := readRawToSlot_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oS + 128) 8 dst 26 32 h2 .bv256 ck
        (by simpa only [List.length_append, readRawToSpineCode_length, Nat.add_assoc] using hbSome.left.left.left.right)
        fp hp0 a (S0 + 513) m0 q0 bs_all (BitCodec.encode ck) hw (by omega) le_rfl (by decide) (by omega) rfl hl3 (by omega)
        (fun t ht => by
          symm; have hb' := (getElem_idx_eq bs_all (by omega : S0 + 513 + t = S0 + 1 + (512 + t)) (by omega)).trans (hsc_body (512 + t) (by omega))
          rw [hb', List.getElem_append_left (by simp [hl1, hl2, hl3]; omega), List.getElem_append_right (by simp [hl1, hl2])]; simp [hl1, hl2])
        hfL (fits_mono hfh (by simp only [h2, h1, w256, Nat.reduceMul]; omega))
      obtain ⟨g4, hg4⟩ := readRawBlob_det (spec := spec) (M := M) 5 (oS + 192) dst
        (by simpa only [List.length_append, readRawToSpineCode_length, Nat.add_assoc] using hbSome.left.left.right)
        fp hp0 a h3 (S0 + 769) 4 m0 q0 bs_all (BitCodec.encode idx) hw (by omega) (by decide) (by omega) hl4 (by omega)
        (fun t ht => by
          symm; have hb' := (getElem_idx_eq bs_all (by omega : S0 + 769 + t = S0 + 1 + (768 + t)) (by omega)).trans (hsc_body (768 + t) (by omega))
          rw [hb', List.getElem_append_right (by simp [hl1, hl2, hl3])]; simp [hl1, hl2, hl3])
        hfL (fits_mono hfh (by simp only [h3, h2, h1, w256, Nat.reduceMul]; omega))
      have hbLd : BlockAt p (oS + 248) (scLoadScratchCode dst) := by
        simpa only [List.length_append, readRawToSpineCode_length, readRawBlobCode_length, Nat.add_assoc] using hbSome.left.right
      obtain ⟨_, hL12⟩ := load2Hp0_det (spec := spec) (M := M) (oS + 248) dst 24 25 xD xE hbLd.left fp hp0 a m0 q0 bs_all (S0 + 801) hw (by omega) (by omega) hd_fp hfh0
      have hL3 := loadHp0Off_det (spec := spec) (M := M) (oS + 264) dst 26 xP (by simpa [scLoadScratchCode, Nat.add_assoc] using hbLd.right)
        fp hp0 a m0 q0 bs_all (S0 + 801) hw (by omega) hd_fp hfh0
      have hLdAll := DetB.len_eq (len' := 24) (det_seq hL12 hL3 (fun _ _ _ h => h.1)) rfl
      have hAl := det_rd_alloc (spec := spec) (M := M)
        (P := fun c => c.data.regs regHp = h4 ∧ c.data.regs xD = h_in ∧ c.data.regs xE = h1 ∧ c.data.regs xP = h2 ∧ c.data.regs xF = h3 ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) h4 c.data.mem (.base .pk) pub h_in ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) h4 c.data.mem (.base .bv256) priv_bv h1 ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) h4 c.data.mem (.base .bv256) ck h2 ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) h4 c.data.mem (.base .u32) idx h3)
        (Q := fun c c' => c'.data.regs regHp = h4 + 7 ∧ c'.data.regs u3 = h4 + 6 ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) (h4 + 7) c'.data.mem (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt)))
            (some (evalSenderChain sc)) (h4 + 6) ∧ AgreeOn 0 h4 c.data.mem c'.data.mem)
        scAllocCode 16 (by simpa only [List.length_append, readRawToSpineCode_length, readRawBlobCode_length, scLoadScratchCode_length, Nat.add_assoc] using hbSome.right)
        w dst fp hp0 a (S0 + 801) m0 q0 bs_all
        (fun _ _ ⟨hH, _⟩ => by
          gsafe [scAllocCode, hH]
          exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh (by omega), fits_mono hfh (by omega),
            fits_mono hfh (by omega), fits_mono hfh (by omega), fits_mono hfh (by omega), fits_mono hfh (by omega), fits_mono hfh (by omega)⟩)
        (fun _ _ ⟨hH, _⟩ => by gsimp [scAllocCode, hH]; omega)
        (fun c _ ⟨hH, hxD, hxE, hxP, hxF, _⟩ x hx => by
          have hm : (execs scAllocCode c).data.mem = Function.update (Function.update (Function.update (Function.update
              (Function.update (Function.update (Function.update c.data.mem h4 h_in) (h4 + 1) h1) (h4 + 2) h2)
              (h4 + 3) h3) (h4 + 4) h4) (h4 + 5) (h4 + 2)) (h4 + 6) (h4 + 4) := by gsimp [scAllocCode, hH, hxD, hxE, hxP, hxF]
          rw [hm]; upd_ne)
        (fun c _ ⟨hH, hxD, hxE, hxP, hxF, hRp, hRpr, hRck, hRidx⟩ =>
          have hm : (execs scAllocCode c).data.mem = Function.update (Function.update (Function.update (Function.update
              (Function.update (Function.update (Function.update c.data.mem h4 h_in) (h4 + 1) h1) (h4 + 2) h2)
              (h4 + 3) h3) (h4 + 4) h4) (h4 + 5) (h4 + 2)) (h4 + 6) (h4 + 4) := by gsimp [scAllocCode, hH, hxD, hxE, hxP, hxF]
          have hag : AgreeOn 0 h4 c.data.mem (execs scAllocCode c).data.mem := fun x _ hx => by rw [hm]; upd_ne
          have hags : AgreeOn (hp0 + 30) h4 c.data.mem (execs scAllocCode c).data.mem := hag.mono (by omega) le_rfl
          ⟨by gsimp [scAllocCode, hH], by gsimp [scAllocCode, hH],
           ⟨by omega, by omega, by omega, by
              rw [hm]; upd_ne; refine ⟨by omega, by omega, by omega, ?_, ?_⟩
              · upd_ne; refine ⟨by omega, by omega, by omega, ?_, ?_⟩
                · upd_ne; rw [← hm]; exact Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hags (by omega) (.base .pk) pub h_in hRp
                · upd_ne; rw [← hm]; exact Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hags (by omega) (.base .bv256) priv_bv h1 hRpr
              · rw [show h4 + 4 + 1 = h4 + 5 by omega]; upd_ne; refine ⟨by omega, by omega, by omega, ?_, ?_⟩
                · upd_ne; rw [← hm]; exact Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hags (by omega) (.base .bv256) ck h2 hRck
                · rw [show h4 + 2 + 1 = h4 + 3 by omega]; upd_ne; rw [← hm]; exact Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hags (by omega) (.base .u32) idx h3 hRidx⟩,
           hag⟩)
      have hs1 := hg1.mono'
        (Pre' := fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1) c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in)
        (Q' := fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 257) c' ∧ c'.data.regs regHp = h1 ∧ c'.data.mem (hp0 + 24) = h_in ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) h1 c'.data.mem (.base .pk) pub h_in ∧
          ∀ x < h_in, x ≠ hp0 + 24 → c'.data.mem x = m_in x)
        (fun _ h => ⟨h.1, le_of_eq h.2.2⟩) (fun _ _ ⟨_, hm, hh⟩ ⟨hR, hH, hm24, hRp, hk⟩ =>
          have hH' : _ = h1 := by rw [hH, hh]; simp only [h1, w256, Nat.reduceMul]; omega
          ⟨by simpa [show S0 + 1 + 8 * 32 = S0 + 257 by omega] using hR, hH', by rw [hm24, hh],
           by rw [hH', hh] at hRp; exact Repr_mono_hb (S := atomicSig ℓ Pt) (by omega) (.base .pk) pub h_in hRp,
           fun x hx hne => (hk x (by omega) hne).trans (congrFun hm x)⟩) le_rfl
      have hs12 : DetB (spec := spec) w M p oS 128 _ _
          (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 513) c' ∧ c'.data.regs regHp = h2 ∧
            c'.data.mem (hp0 + 24) = h_in ∧ c'.data.mem (hp0 + 25) = h1 ∧
            Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) h2 c'.data.mem (.base .pk) pub h_in ∧
            Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) h2 c'.data.mem (.base .bv256) priv_bv h1 ∧
            ∀ x < h_in, x ≠ hp0 + 24 → x ≠ hp0 + 25 → c'.data.mem x = m_in x) 2734 :=
        (DetB.len_eq (len' := 128) (det_seq hs1 hg2 (fun _ _ _ h => ⟨h.1, le_of_eq h.2.1⟩)) rfl).mono' (fun _ h => h)
          (fun _ _ _ ⟨⟨_, hH1, hm24, hRp, hk1⟩, ⟨hR2, hH2, hm25, hRpr, hk2⟩⟩ =>
            have hH2' : _ = h2 := by rw [hH2, hH1]; simp only [h2, w256, Nat.reduceMul]; omega
            ⟨by simpa [show S0 + 257 + 8 * 32 = S0 + 513 by omega] using hR2, hH2',
             by rw [hk2 (hp0 + 24) (by rw [hH1]; omega) (by omega), hm24], by rw [hm25, hH1],
             Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) (fun x hx1 hx2 => hk2 x (by rw [hH1]; exact hx2) (by omega)) (Nat.le_add_right _ _) (.base .pk) pub h_in hRp,
             by rw [hH2', hH1] at hRpr; exact Repr_mono_hb (S := atomicSig ℓ Pt) (by omega) (.base .bv256) priv_bv h1 hRpr,
             fun x hx h24 h25 => (hk2 x (by rw [hH1]; omega) h25).trans (hk1 x hx h24)⟩) (by decide)
      have hs123 : DetB (spec := spec) w M p oS 192 _ _
          (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 769) c' ∧ c'.data.regs regHp = h3 ∧
            c'.data.mem (hp0 + 24) = h_in ∧ c'.data.mem (hp0 + 25) = h1 ∧ c'.data.mem (hp0 + 26) = h2 ∧
            Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) h3 c'.data.mem (.base .pk) pub h_in ∧
            Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) h3 c'.data.mem (.base .bv256) priv_bv h1 ∧
            Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) h3 c'.data.mem (.base .bv256) ck h2 ∧
            ∀ x < h_in, x ≠ hp0 + 24 → x ≠ hp0 + 25 → x ≠ hp0 + 26 → c'.data.mem x = m_in x) 4101 :=
        (DetB.len_eq (len' := 192) (det_seq hs12 hg3 (fun _ _ _ h => ⟨h.1, le_of_eq h.2.1⟩)) rfl).mono' (fun _ h => h)
          (fun _ _ _ ⟨⟨_, hH2, hm24, hm25, hRp, hRpr, hk12⟩, ⟨hR3, hH3, hm26, hRck, hk3⟩⟩ =>
            have hH3' : _ = h3 := by rw [hH3, hH2]; simp only [h3, w256, Nat.reduceMul]; omega
            have hag : AgreeOn (hp0 + 30) h2 _ _ := fun x hx1 hx2 => hk3 x (by rw [hH2]; exact hx2) (by omega)
            ⟨by simpa [show S0 + 513 + 8 * 32 = S0 + 769 by omega] using hR3, hH3',
             by rw [hk3 (hp0 + 24) (by rw [hH2]; omega) (by omega), hm24], by rw [hk3 (hp0 + 25) (by rw [hH2]; omega) (by omega), hm25],
             by rw [hm26, hH2], Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hag (Nat.le_add_right _ _) (.base .pk) pub h_in hRp,
             Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hag (Nat.le_add_right _ _) (.base .bv256) priv_bv h1 hRpr,
             by rw [hH3', hH2] at hRck; exact Repr_mono_hb (S := atomicSig ℓ Pt) (by omega) (.base .bv256) ck h2 hRck,
             fun x hx h24 h25 h26 => (hk3 x (by rw [hH2]; omega) h26).trans (hk12 x hx h24 h25)⟩) (by decide)
      have hs1234 : DetB (spec := spec) w M p oS 248 _ _
          (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 801) c' ∧ c'.data.regs regHp = h4 ∧ c'.data.regs xF = h3 ∧
            c'.data.mem (hp0 + 24) = h_in ∧ c'.data.mem (hp0 + 25) = h1 ∧ c'.data.mem (hp0 + 26) = h2 ∧
            Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) h4 c'.data.mem (.base .pk) pub h_in ∧
            Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) h4 c'.data.mem (.base .bv256) priv_bv h1 ∧
            Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) h4 c'.data.mem (.base .bv256) ck h2 ∧
            Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) h4 c'.data.mem (.base .u32) idx h3 ∧
            ∀ x < h_in, x ≠ hp0 + 24 → x ≠ hp0 + 25 → x ≠ hp0 + 26 → c'.data.mem x = m_in x) 4284 :=
        (DetB.len_eq (len' := 248) (det_seq hs123 hg4 (fun _ _ _ h => ⟨h.1, h.2.1⟩)) rfl).mono' (fun _ h => h)
          (fun _ _ _ ⟨⟨_, _, hm24, hm25, hm26, hRp, hRpr, hRck, hk123⟩, ⟨hR4, hH4, hxF4, ⟨hm_hdr4, _, hbd4, hunp4⟩, hag4⟩⟩ =>
            have hH4' : _ = h4 := hH4.trans (by simp only [h4, w32, Nat.reduceMul, Nat.add_assoc])
            have hag34 : AgreeOn (hp0 + 30) h3 _ _ := hag4.mono (Nat.zero_le _) le_rfl
            ⟨by simpa [Nat.add_assoc] using hR4, hH4', hxF4,
             (hag4 (hp0 + 24) (Nat.zero_le _) (by omega)).trans hm24,
             (hag4 (hp0 + 25) (Nat.zero_le _) (by omega)).trans hm25,
             (hag4 (hp0 + 26) (Nat.zero_le _) (by omega)).trans hm26,
             Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hag34 (Nat.le_add_right _ _) (.base .pk) pub h_in hRp,
             Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hag34 (Nat.le_add_right _ _) (.base .bv256) priv_bv h1 hRpr,
             Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hag34 (Nat.le_add_right _ _) (.base .bv256) ck h2 hRck,
             ⟨by omega, by change Fits w (BitCodec.encode idx).length; rw [hl4]; exact fits_two_pow_le hw (by norm_num), hm_hdr4, by omega, by rw [← hH4']; exact hbd4, hunp4⟩,
             fun x hx h24 h25 h26 => (hag4 x (Nat.zero_le _) (by omega)).trans (hk123 x hx h24 h25 h26)⟩) (by decide)
      have hs5 := DetB.len_eq (len' := 272) (det_seq hs1234 hLdAll (fun _ _ _ h => h.1)) rfl
      have hs6 := DetB.len_eq (len' := 288) (det_seq hs5 hAl
        (fun _ _ _ ⟨⟨_, hH4, hxF4, hm24, hm25, hm26, hRp, hRpr, hRck, hRidx, _⟩,
          ⟨⟨_, hm5a, hh5a, hxD, hxE, hk5a⟩, ⟨hR5, hm5b, hh5b, hxP, hk5b⟩⟩⟩ =>
          ⟨hR5, hh5b.trans (hh5a.trans hH4), (hk5b xD (by decide) (by decide)).trans (hxD.trans hm24),
           (hk5b xE (by decide) (by decide)).trans (hxE.trans hm25), hxP.trans ((congrFun hm5a _).trans hm26),
           (hk5b xF (by decide) (by decide)).trans ((hk5a xF (by decide) (by decide) (by decide)).trans hxF4),
           by rw [hm5b, hm5a]; exact hRp, by rw [hm5b, hm5a]; exact hRpr,
           by rw [hm5b, hm5a]; exact hRck, by rw [hm5b, hm5a]; exact hRidx⟩)) rfl
      exact ⟨_, hs6.mono' (fun _ h => h)
        (fun _ _ _ ⟨⟨⟨_, _, _, _, _, _, _, _, _, _, hk4⟩, ⟨⟨_, hm5a, _⟩, ⟨_, hm5b, _⟩⟩⟩, ⟨hR6, hH6, hu3_6, hRepr6, hag6⟩⟩ =>
          ⟨by simpa [hlen_sc, Nat.add_assoc] using hR6, by rw [hH6]; omega, by rw [hH6]; omega, by rw [hH6, hu3_6]; exact hRepr6,
           fun x hx _ hsp => by rw [hag6 x (Nat.zero_le _) (by omega), hm5b, hm5a]; exact hk4 x hx (by omega) (by omega) (by omega)⟩) (by decide)⟩)

/-! ### Stage 10: `readPqStStageCode` (`pqSt : B 32` → `hp0 + 21`, `129` instrs) -/

@[expose] def readPqStStageCode (dst o : Nat) : List (RAMInstr numRegs) :=
  readBytesBlobCode o ++ storeHp0OffCode dst xF 21

@[simp] theorem readPqStStageCode_length (dst o : Nat) : (readPqStStageCode dst o).length = 129 := by simp [readPqStStageCode]

set_option linter.unusedSimpArgs false in
theorem readPqStStage_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o dst hp_lim : Nat) (hb : BlockAt p o (readPqStStageCode dst o))
    (fp hp0 a S0 : Nat) (pqSt : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat)
    (bs_all : List Bool) (hw : 16 ≤ w) (hS_end : S0 + (BitCodec.encode pqSt).length ≤ bs_all.length)
    (hpq_eq : ∀ t (ht : t < (BitCodec.encode pqSt).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode pqSt)[t]'ht)
    (hfL : Fits w bs_all.length) (hf_enc : Fits w (BitCodec.encode pqSt).length)
    (hfh : Fits w (hp_lim + 1 + wordsFor w (BitCodec.encode pqSt).length + 1)) :
    ∃ g, DetB (spec := spec) w M p o 129
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode pqSt).length) c' ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c.data.regs regHp + (1 + wordsFor w (BitCodec.encode pqSt).length) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) (c'.data.regs regHp) c'.data.mem (.base (.bytes 32)) pqSt (c'.data.mem (hp0 + 21)) ∧
        StageMod hp0 21 (c.data.regs regHp) c.data.mem c'.data.mem) (64 * pqSt.length + 73) := by
  refine det_param _ (fun c => c.data.regs regHp)
    (fun h c => (ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) ∧ c.data.regs regHp = h) _
    (fun c hc => ⟨hc, rfl⟩) (fun h => ?_)
  by_cases hh_ok : h ≤ hp_lim ∧ fp + dst + 2 ≤ a ∧ a + wordsFor w bs_all.length ≤ hp0 ∧ hp0 + 30 ≤ h
  swap; · exact det_vac_of fun _ ⟨⟨hc, hle⟩, hh⟩ => hh_ok ⟨hh ▸ hle, hc.fpa, hc.ahp, hh ▸ hc.hp⟩
  obtain ⟨hh_lim, hfp_a, ha_hp0, hhp0_h⟩ := hh_ok
  obtain ⟨gB, hgB⟩ := readBytesBlob_det (spec := spec) (M := M) o dst hb.left fp hp0 a h S0 pqSt m0 q0 bs_all hw hS_end hpq_eq hfL hf_enc (fits_mono hfh (by omega))
  have hS := storeHp0Off_det (spec := spec) (M := M) (o + 121) dst 21 xF (by simpa only [readBytesBlobCode_length] using hb.right)
    fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode pqSt).length) hw (by omega) (fits_mono hfh (by omega)) (fits_mono hfh (by omega))
  refine ⟨_, (DetB.len_eq (len' := 129) (det_seq (det_pre hgB fun _ h => ⟨h.1.1, h.2⟩) hS (fun _ _ _ h => h.1)) rfl).mono'
    (fun _ h => h) (fun _ _ ⟨_, hh⟩ ⟨⟨_, hH1, hxF1, hblob1, hag1⟩, ⟨hR2, hm2, hH2, _⟩⟩ _ => ?_) (by omega)⟩
  have hH_tot := hH2.trans hH1
  refine ⟨hR2, by rw [hH_tot, hh]; omega, by rw [hH_tot, hh]; omega, ?_,
    fun x hx hne _ => by rw [hh] at hx; rw [hm2, Function.update_of_ne hne, hag1 x (Nat.zero_le _) hx]⟩
  rw [hm2, Function.update_self, hxF1]
  exact Repr_stable w (@sEnc (atomicSig ℓ Pt) _) (fun x hx1 _ => by rw [Function.update_of_ne (by omega)])
    (.base (.bytes 32)) pqSt h ⟨by omega, hf_enc, by rw [hH_tot]; rw [hH1] at hblob1; exact hblob1⟩

/-! ### Stage 11: `readEpStageCode` (`ep : Nat` → `hp0 + 14`, `115` instrs) -/

@[expose] def readEpStageCode (dst o : Nat) : List (RAMInstr numRegs) :=
  readNatCode o ++ storeHp0OffCode dst xD 14

@[simp] theorem readEpStageCode_length (dst o : Nat) : (readEpStageCode dst o).length = 115 := by simp [readEpStageCode]

theorem readEpStage_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o dst : Nat) (hb : BlockAt p o (readEpStageCode dst o))
    (fp hp0 a S0 ep : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hw : 16 ≤ w) (hfep : Fits w ep) (hS_end : S0 + (BitCodec.encode ep).length ≤ bs_all.length)
    (hep_eq : ∀ t (ht : t < (BitCodec.encode ep).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode ep)[t]'ht)
    (hfL : Fits w bs_all.length) (hfh0 : Fits w (hp0 + 30)) :
    ∃ g, DetB (spec := spec) w M p o 115 (ReadSt w dst fp hp0 a m0 q0 bs_all S0) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode ep).length) c' ∧
        c'.data.regs regHp = c.data.regs regHp ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) (c'.data.regs regHp) c'.data.mem .nat ep (c'.data.mem (hp0 + 14)) ∧
        StageMod hp0 14 (c.data.regs regHp) c.data.mem c'.data.mem) (10 * bits ep + 143) := by
  by_cases hfp_ok : fp + dst + 2 ≤ a ∧ a + wordsFor w bs_all.length ≤ hp0
  swap; · exact det_vac_of fun _ hc => hfp_ok ⟨hc.fpa, hc.ahp⟩
  obtain ⟨gN, hgN⟩ := readNat_det (spec := spec) (M := M) o dst hb.left fp hp0 a S0 ep m0 q0 bs_all hw hfep hS_end hep_eq hfL (fits_mono hfh0 (by omega))
  have hS := storeHp0Off_det (spec := spec) (M := M) (o + 107) dst 14 xD (by simpa only [readNatCode_length] using hb.right)
    fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode ep).length) hw (by omega) (fits_mono hfh0 (by omega)) hfh0
  exact ⟨_, (DetB.len_eq (len' := 115) (det_seq hgN hS (fun _ _ _ h => h.1)) rfl).mono' (fun _ h => h)
    (fun _ _ _ ⟨⟨_, hm1, hH1, hxD1⟩, ⟨hR2, hm2, hH2, _⟩⟩ =>
      ⟨hR2, hH2.trans hH1, ⟨by rw [hm2, Function.update_self, hxD1], hfep⟩,
       fun x _ hne _ => by rw [hm2, Function.update_of_ne hne, hm1]⟩) (by omega)⟩

end SplitStagesFixed

/-! ## 7. Stage 12: `readCEpsStageCode` (`cEps : List Nat` → `hp0 + 16`, `247` instrs) -/

section SplitStageCEps

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem take_succ_flatMap {α β : Type} (f : α → List β) (l : List α) (j : Nat) (hj : j < l.length) :
    (l.take (j + 1)).flatMap f = (l.take j).flatMap f ++ f (l[j]'hj) :=
  take_succ_flatMap_g f l j hj

theorem take_flatMap_length_le {α β : Type} (f : α → List β) (l : List α) (k : Nat) :
    ((l.take k).flatMap f).length ≤ (l.flatMap f).length :=
  take_flatMap_length_le_g f l k

theorem loopTimeVar_list {α : Type} (l : List α) (f g : α → Nat) (hfg : ∀ x, f x + 2 ≤ g x) :
    ∀ K (_hK : K ≤ l.length),
      loopTimeVar (fun k => if h : k + 1 ≤ l.length then f (l[l.length - (k + 1)]'(by omega)) else 0) K ≤
        1 + ((l.drop (l.length - K)).map g).sum :=
  loopTimeVar_list_g l f g hfg

@[expose] def cEpsAllocHdrCode : List (RAMInstr numRegs) :=
  [.const xE 0, .const u4 1, .copy u3 regHp, .store u3 xE, .bin .add xD u3 u4, .store xD xE, .bin .add regHp xD u4]

@[expose] def cEpsInitCode (dst : Nat) : List (RAMInstr numRegs) :=
  cEpsAllocHdrCode ++ storeHp0OffCode dst u3 16 ++ storeHp0OffCode dst xE 27 ++ storeHp0OffCode dst xD 28 ++ skipTagCheckCode

@[expose] def cEpsSnocCoreCode : List (RAMInstr numRegs) :=
  [.const u4 1, .const u5 0, .copy u3 regHp, .store u3 xD, .bin .add u2 u3 u4, .store u2 u5,
   .store xE u3, .copy xE u2, .bin .add xF xF u4, .bin .add regHp u2 u4]

@[expose] def cEpsSnocCode (dst : Nat) : List (RAMInstr numRegs) :=
  loadHp0OffCode dst xE 28 ++ loadHp0OffCode dst xF 27 ++ cEpsSnocCoreCode ++
  storeHp0OffCode dst xE 28 ++ storeHp0OffCode dst xF 27

@[expose] def cEpsBodyCode (dst oB : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xS xS u5] ++ readNatCode (oB + 2) ++ cEpsSnocCode dst ++ skipTagCheckCode

@[expose] def cEpsLoop (dst oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oL + 175) :: cEpsBodyCode dst (oL + 1) ++ [.jump oL]

@[expose] def cEpsFinishCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xS xS u5] ++ loadHp0OffCode dst xD 16 ++ loadHp0OffCode dst xE 27 ++ [.store xD xE]

@[expose] def readCEpsStageCode (dst o : Nat) : List (RAMInstr numRegs) :=
  cEpsInitCode dst ++ cEpsLoop dst (o + 53) ++ cEpsFinishCode dst

@[simp] theorem cEpsAllocHdrCode_length : cEpsAllocHdrCode.length = 7 := rfl
@[simp] theorem cEpsInitCode_length (dst : Nat) : (cEpsInitCode dst).length = 53 := by simp [cEpsInitCode]
@[simp] theorem cEpsSnocCoreCode_length : cEpsSnocCoreCode.length = 10 := rfl
@[simp] theorem cEpsSnocCode_length (dst : Nat) : (cEpsSnocCode dst).length = 42 := by simp [cEpsSnocCode]
@[simp] theorem cEpsBodyCode_length (dst oB : Nat) : (cEpsBodyCode dst oB).length = 173 := by simp [cEpsBodyCode]
@[simp] theorem cEpsLoop_length (dst oL : Nat) : (cEpsLoop dst oL).length = 175 := by simp [cEpsLoop]
@[simp] theorem cEpsFinishCode_length (dst : Nat) : (cEpsFinishCode dst).length = 19 := by simp [cEpsFinishCode]
@[simp] theorem readCEpsStageCode_length (dst o : Nat) : (readCEpsStageCode dst o).length = 247 := by simp [readCEpsStageCode]

private theorem blockAt_pair {o : Nat} {a b : List (RAMInstr numRegs)}
    (ha : BlockAt p o a) (hb : BlockAt p (o + a.length) b) : BlockAt p o (a ++ b) := fun i hi => by
  rw [List.length_append] at hi
  by_cases h1 : i < a.length
  · rw [List.getElem?_append_left h1]; exact ha i h1
  · rw [List.getElem?_append_right (by omega), show o + i = o + a.length + (i - a.length) by omega]; exact hb (i - a.length) (by omega)

private theorem flatMap_cons_split {α : Type} (f : α → List Bool) (xs : List α) {j : Nat} (hj : j < xs.length) :
    xs.flatMap (fun x => true :: f x) =
      ((xs.take j).flatMap fun x => true :: f x) ++ (true :: f (xs[j]'hj)) ++ ((xs.drop (j + 1)).flatMap fun x => true :: f x) := by
  conv_lhs => rw [← List.take_append_drop (j + 1) xs, List.flatMap_append, take_succ_flatMap _ xs j hj]

private theorem flatMap_tag_lt {α : Type} (f : α → List Bool) (xs : List α) (rest : List Bool) {j : Nat} (hj : j < xs.length) :
    let Pj := ((xs.take j).flatMap fun x => true :: f x).length
    ∃ hlt : Pj < ((xs.flatMap fun x => true :: f x) ++ rest).length, (((xs.flatMap fun x => true :: f x) ++ rest))[Pj]'hlt = true := by
  intro Pj; have hsp := flatMap_cons_split f xs hj
  have h1 : Pj < (xs.flatMap fun x => true :: f x).length := by rw [hsp]; simp only [List.length_append, List.length_cons]; change Pj < Pj + _ + _; omega
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  rw [List.getElem_append_left h1]
  have hg : (xs.flatMap fun x => true :: f x)[Pj]'h1 = (((xs.take j).flatMap fun x => true :: f x) ++ (true :: f (xs[j]'hj)) ++
      ((xs.drop (j + 1)).flatMap fun x => true :: f x))[Pj]'(by rw [← hsp]; exact h1) := by congr 1
  rw [hg, List.getElem_append_left (by simp only [List.length_append, List.length_cons]; change Pj + 0 < Pj + _; omega),
    List.getElem_append_right (le_rfl : Pj ≤ Pj)]; dsimp only [Pj]; simp

private theorem flatMap_tag_end {α : Type} (f : α → List Bool) (xs : List α) (b0 : Bool) (rest : List Bool) :
    let P_all := (xs.flatMap fun x => true :: f x).length
    ∃ hlt : P_all < ((xs.flatMap fun x => true :: f x) ++ (b0 :: rest)).length,
      (((xs.flatMap fun x => true :: f x) ++ (b0 :: rest)))[P_all]'hlt = b0 :=
  ⟨by simp only [List.length_append, List.length_cons]; omega, by rw [List.getElem_append_right le_rfl]; simp⟩

private theorem flatMap_elem_bit {α : Type} (f : α → List Bool) (xs : List α) (rest : List Bool)
    {j t : Nat} (hj : j < xs.length) (ht : t < (f (xs[j]'hj)).length) :
    let Pj := ((xs.take j).flatMap fun x => true :: f x).length
    ∃ hlt : Pj + 1 + t < ((xs.flatMap fun x => true :: f x) ++ rest).length,
      (((xs.flatMap fun x => true :: f x) ++ rest))[Pj + 1 + t]'hlt = (f (xs[j]'hj))[t]'ht := by
  intro Pj; have hsp := flatMap_cons_split f xs hj
  have h1 : Pj + 1 + t < (xs.flatMap fun x => true :: f x).length := by rw [hsp]; simp only [List.length_append, List.length_cons]; change Pj + 1 + t < Pj + _ + _; omega
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  rw [List.getElem_append_left h1]
  have hg : (xs.flatMap fun x => true :: f x)[Pj + 1 + t]'h1 = (((xs.take j).flatMap fun x => true :: f x) ++ (true :: f (xs[j]'hj)) ++
      ((xs.drop (j + 1)).flatMap fun x => true :: f x))[Pj + 1 + t]'(by rw [← hsp]; exact h1) := by congr 1
  rw [hg, List.getElem_append_left (by simp only [List.length_append, List.length_cons]; change Pj + 1 + t < Pj + _; omega),
    List.getElem_append_right (by omega : Pj ≤ Pj + 1 + t)]
  simp only [show Pj + 1 + t - ((xs.take j).flatMap fun x => true :: f x).length = t + 1 by dsimp only [Pj]; omega, List.getElem_cons_succ]

private theorem streamList_tag_bit {α : Type} (f : α → List Bool) (xs : List α) {bs_all : List Bool} {S0 : Nat}
    (hS_end : S0 + ((xs.flatMap fun x => true :: f x) ++ [false]).length ≤ bs_all.length)
    (heq : ∀ t (ht : t < ((xs.flatMap fun x => true :: f x) ++ [false]).length),
      bs_all[S0 + t]'(by omega) = ((xs.flatMap fun x => true :: f x) ++ [false])[t]'ht)
    (j : Nat) (hj : j ≤ xs.length) :
    let Pj := ((xs.take j).flatMap fun x => true :: f x).length
    ∃ hlt : S0 + Pj < bs_all.length, bs_all[S0 + Pj]'hlt = decide (j < xs.length) := by
  intro Pj; have hPj_le := take_flatMap_length_le (fun x => true :: f x) xs j
  have hlen : ((xs.flatMap fun x => true :: f x) ++ [false]).length = (xs.flatMap fun x => true :: f x).length + 1 := by simp
  refine ⟨by omega, ?_⟩; rw [heq Pj (by omega)]
  rcases (show j < xs.length ∨ j = xs.length by omega) with hlt | rfl
  · simp only [hlt, decide_true]; exact (flatMap_tag_lt f xs [false] hlt).2
  · simp only [lt_irrefl, decide_false]; dsimp only [Pj]; simp only [List.take_length]; exact (flatMap_tag_end f xs false []).2

private theorem streamList_elem_bit {α : Type} (f : α → List Bool) (xs : List α) (rest : List Bool)
    {bs_all : List Bool} {S0 : Nat}
    (hS_end : S0 + ((xs.flatMap fun x => true :: f x) ++ rest).length ≤ bs_all.length)
    (heq : ∀ t (ht : t < ((xs.flatMap fun x => true :: f x) ++ rest).length),
      bs_all[S0 + t]'(by omega) = ((xs.flatMap fun x => true :: f x) ++ rest)[t]'ht)
    {j t : Nat} (hj : j < xs.length) (ht : t < (f (xs[j]'hj)).length) :
    let Pj := ((xs.take j).flatMap fun x => true :: f x).length
    ∃ hlt : S0 + Pj + 1 + t < bs_all.length, bs_all[S0 + Pj + 1 + t]'hlt = (f (xs[j]'hj))[t]'ht := by
  intro Pj; have hf := flatMap_elem_bit f xs rest hj ht
  refine ⟨by have := hf.1; omega, ((getElem_idx_eq bs_all (by omega : S0 + Pj + 1 + t = S0 + (Pj + 1 + t)) (by have := hf.1; omega)).trans
    (heq (Pj + 1 + t) hf.1)).trans hf.2⟩

set_option linter.unusedSimpArgs false in
private theorem tailListInitBase_det (o dst sHdr sLen sTail : Nat)
    (hb : BlockAt p o (cEpsAllocHdrCode ++ storeHp0OffCode dst u3 sHdr ++ storeHp0OffCode dst xE sLen ++ storeHp0OffCode dst xD sTail))
    (fp hp0 a S0 h_in : Nat) (m0 m_in : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hw : 16 ≤ w) (hsHdr : sHdr < 30) (hsLen : sLen < 30) (hsTail : sTail < 30)
    (hd_fp : Fits w (fp + dst)) (hfh0 : Fits w (hp0 + 30)) (hfh_in : Fits w (h_in + 2)) (hhp0_h : hp0 + 30 ≤ h_in) :
    ∃ g, DetB (spec := spec) w M p o 31
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in) g
      (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c' ∧ c'.data.regs regHp = h_in + 2 ∧
        c'.data.mem = Function.update (Function.update (Function.update
          (Function.update (Function.update m_in h_in 0) (h_in + 1) 0) (hp0 + sHdr) h_in) (hp0 + sLen) 0) (hp0 + sTail) (h_in + 1)) 31 := by
  have hIA := det_rd_alloc (spec := spec) (M := M) (P := fun c => c.data.mem = m_in ∧ c.data.regs regHp = h_in)
    (Q := fun _ c' => c'.data.regs regHp = h_in + 2 ∧ c'.data.regs u3 = h_in ∧ c'.data.regs xE = 0 ∧
      c'.data.regs xD = h_in + 1 ∧ c'.data.mem = Function.update (Function.update m_in h_in 0) (h_in + 1) 0)
    cEpsAllocHdrCode 7 hb.left.left.left w dst fp hp0 a S0 m0 q0 bs_all
    (fun _ _ ⟨_, hh⟩ => by gsafe [cEpsAllocHdrCode, hh]; exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), fits_mono hfh_in (by omega), hfh_in⟩)
    (fun _ _ ⟨_, hh⟩ => by gsimp [cEpsAllocHdrCode, hh]; omega)
    (fun c _ ⟨hm, hh⟩ x hx => by
      have hm' : (execs cEpsAllocHdrCode c).data.mem = Function.update (Function.update m_in h_in 0) (h_in + 1) 0 := by gsimp [cEpsAllocHdrCode, hm, hh]
      rw [hm', hm]; upd_ne)
    (fun _ _ ⟨hm, hh⟩ => ⟨by gsimp [cEpsAllocHdrCode, hh], by gsimp [cEpsAllocHdrCode, hh], by gsimp [cEpsAllocHdrCode],
      by gsimp [cEpsAllocHdrCode, hh], by gsimp [cEpsAllocHdrCode, hm, hh]⟩)
  have hS1 := storeHp0Off_det (spec := spec) (M := M) (o + 7) dst sHdr u3 (by simpa only [cEpsAllocHdrCode_length] using hb.left.left.right) fp hp0 a m0 q0 bs_all S0 hw hsHdr hd_fp hfh0
  have hS2 := storeHp0Off_det (spec := spec) (M := M) (o + 15) dst sLen xE (by simpa only [List.length_append, cEpsAllocHdrCode_length, storeHp0OffCode_length, Nat.add_assoc] using hb.left.right) fp hp0 a m0 q0 bs_all S0 hw hsLen hd_fp hfh0
  have hS3 := storeHp0Off_det (spec := spec) (M := M) (o + 23) dst sTail xD (by simpa only [List.length_append, cEpsAllocHdrCode_length, storeHp0OffCode_length, Nat.add_assoc] using hb.right) fp hp0 a m0 q0 bs_all S0 hw hsTail hd_fp hfh0
  have h12 := DetB.len_eq (len' := 15) (det_seq hIA hS1 (fun _ _ _ h => h.1)) rfl
  have h123 := DetB.len_eq (len' := 23) (det_seq h12 hS2 (fun _ _ _ ⟨_, h⟩ => h.1)) rfl
  have h1234 := DetB.len_eq (len' := 31) (det_seq h123 hS3 (fun _ _ _ ⟨_, h⟩ => h.1)) rfl
  exact ⟨_, h1234.mono' (fun _ h => h) (fun _ _ _ ⟨⟨⟨⟨_, hH0, hu3, hxE, hxD, hm0⟩, ⟨_, hm1, hH1, hk1⟩⟩, ⟨_, hm2, hH2, hk2⟩⟩, ⟨hR3, hm3, hH3, _⟩⟩ =>
    ⟨hR3, by rw [hH3, hH2, hH1, hH0], by rw [hm3, hm2, hm1, hm0, hu3, hk1 xE (by decide) (by decide), hxE,
      hk2 xD (by decide) (by decide), hk1 xD (by decide) (by decide), hxD]⟩) le_rfl⟩

private theorem tailListFinishCore_det (o dst sHdr sLen : Nat)
    (hb : BlockAt p o (loadHp0OffCode dst xD sHdr ++ loadHp0OffCode dst xE sLen ++ [.store xD xE]))
    (fp hp0 a S h_in n_len : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hw : 16 ≤ w) (hsHdr : sHdr ≤ 30) (hsLen : sLen ≤ 30) (hd_fp : Fits w (fp + dst)) (hfh0 : Fits w (hp0 + 30)) (hhp0_h : hp0 + 30 ≤ h_in) :
    ∃ g, DetB (spec := spec) w M p o 17
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S c ∧ c.data.mem (hp0 + sHdr) = h_in ∧ c.data.mem (hp0 + sLen) = n_len) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.mem = Function.update c.data.mem h_in n_len) 17 := by
  obtain ⟨_, hL⟩ := load2Hp0_det (spec := spec) (M := M) o dst sHdr sLen xD xE hb.left fp hp0 a m0 q0 bs_all S hw hsHdr hsLen hd_fp hfh0
  have hSt := storeXDXE_det (spec := spec) (w := w) (M := M) (o + 16) dst (by simpa [Nat.add_assoc] using hb.right) fp hp0 a S h_in n_len m0 q0 bs_all hhp0_h
  have hL' := hL.mono' (Pre' := fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S c ∧ c.data.mem (hp0 + sHdr) = h_in ∧ c.data.mem (hp0 + sLen) = n_len)
    (Q' := fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs xD = h_in ∧ c'.data.regs xE = n_len)
    (fun _ h => h.1) (fun _ _ ⟨_, h1, h2⟩ ⟨hR, hm, hh, hD, hE, _⟩ => ⟨hR, hm, hh, hD.trans h1, hE.trans h2⟩) le_rfl
  exact ⟨_, (DetB.len_eq (len' := 17) (det_seq hL' hSt (fun _ _ _ ⟨hR, _, _, hD, hE⟩ => ⟨hR, hD, hE⟩)) rfl).mono'
    (fun _ h => h) (fun _ _ _ ⟨⟨_, hm1, hh1, _, _⟩, ⟨hR2, hh2, hm2⟩⟩ => ⟨hR2, hh2.trans hh1, by rw [hm2, hm1]⟩) le_rfl⟩

set_option linter.unusedSimpArgs false in
private theorem skipList_det {α : Type} [BitCodec α]
    (o dst lb : Nat) (bodyCode : List (RAMInstr numRegs)) (hlen_body : bodyCode.length = lb)
    (hb : BlockAt p o (skipTagCheckCode ++ (.branch (.eq u3 u4) (o + (lb + 24)) :: bodyCode ++ [.jump (o + 22)]) ++ [.const u5 1, .bin .add xS xS u5]))
    (fp hp0 a S0 : Nat) (xs : List α) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (hw : 16 ≤ w)
    (hS_end : S0 + ((xs.flatMap fun x => true :: BitCodec.encode x) ++ [false]).length ≤ bs_all.length)
    (hxs_eq : ∀ t (ht : t < ((xs.flatMap fun x => true :: BitCodec.encode x) ++ [false]).length),
      bs_all[S0 + t]'(by omega) = ((xs.flatMap fun x => true :: BitCodec.encode x) ++ [false])[t]'ht)
    (hfL : Fits w bs_all.length) (hfh0 : Fits w hp0) (fTime fBound : α → Nat) (hfg : ∀ x, fTime x + 2 ≤ fBound x)
    (hElem : ∀ (m_in : Nat → Nat) (h_in j : Nat) (hj : j < xs.length),
      let Pj := ((xs.take j).flatMap fun x => true :: BitCodec.encode x).length
      let Pj1 := ((xs.take (j + 1)).flatMap fun x => true :: BitCodec.encode x).length
      BlockAt p (o + 23) bodyCode →
      (∀ t (ht : t < (BitCodec.encode (xs[j]'hj)).length),
        bs_all[S0 + Pj + 1 + t]'(streamList_elem_bit BitCodec.encode xs [false] hS_end hxs_eq hj ht).1 = (BitCodec.encode (xs[j]'hj))[t]'ht) →
      (htag1 : S0 + Pj1 < bs_all.length) →
      ∃ gB, DetB (spec := spec) w M p (o + 23) lb
        (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj) c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in) gB
        (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj1) c' ∧ c'.data.mem = m_in ∧ c'.data.regs regHp = h_in ∧
          c'.data.regs u3 = (if bs_all[S0 + Pj1]'htag1 then 1 else 0) ∧ c'.data.regs u4 = 0) (fTime (xs[j]'hj))) :
    ∃ g, DetB (spec := spec) w M p o (lb + 26) (ReadSt w dst fp hp0 a m0 q0 bs_all S0) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + ((xs.flatMap fun x => true :: BitCodec.encode x) ++ [false]).length) c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp) (25 + (xs.map fBound).sum) := by
  obtain ⟨hbr, hj, hbody⟩ := blockAt_while_parts (lb := lb) (by
    simpa only [skipTagCheckCode_length, show o + (lb + 24) = (o + 22) + lb + 2 by omega] using hb.left.right) hlen_body
  have hbPost : BlockAt p (o + (lb + 24)) [.const u5 1, .bin .add xS xS u5] := by
    simpa only [List.length_append, List.length_cons, List.length_nil, skipTagCheckCode_length, hlen_body,
      show o + (22 + (lb + 1 + 1)) = o + (lb + 24) by omega] using hb.right
  refine det_param _ (fun c => (c.data.mem, c.data.regs regHp))
    (fun mh c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.mem = mh.1 ∧ c.data.regs regHp = mh.2) _
    (fun c hc => ⟨hc, rfl, rfl⟩) (fun ⟨m_in, h_in⟩ => ?_)
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let j := xs.length - k
    k ≤ xs.length ∧ ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + ((xs.take j).flatMap fun x => true :: BitCodec.encode x).length) c ∧
    c.data.mem = m_in ∧ c.data.regs regHp = h_in ∧ c.data.regs u3 = (if k = 0 then 0 else 1) ∧ c.data.regs u4 = 0
  have hS0_lt : S0 < bs_all.length := by simpa using (streamList_tag_bit BitCodec.encode xs hS_end hxs_eq 0 (Nat.zero_le _)).1
  obtain ⟨gChk0, hgChk0⟩ := skipTagCheck_det (spec := spec) (M := M) o dst hb.left.left fp hp0 a S0 m0 q0 bs_all hw hS0_lt hfL hfh0
  have hInit : DetB (spec := spec) w M p o 22
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in) gChk0 (fun _ c' => Inv xs.length c') 22 :=
    hgChk0.mono' (fun _ h => h.1) (fun _ _ ⟨_, hm, hh⟩ ⟨hR, hm', hu3, hu4, hk⟩ =>
      have htag0 := (getElem_idx_eq bs_all (by simp) hS0_lt).trans (streamList_tag_bit BitCodec.encode xs hS_end hxs_eq 0 (Nat.zero_le _)).2
      ⟨le_rfl, by simpa [Nat.sub_self] using hR, hm'.trans hm, (hk regHp (by decide)).trans hh,
       by rw [hu3, htag0]; rcases Nat.eq_zero_or_pos xs.length with hz | hp
          · simp [hz]
          · simp [hp, Nat.ne_of_gt hp], hu4⟩) le_rfl
  let tB : Nat → Nat := fun k => if h : k + 1 ≤ xs.length then fTime (xs[xs.length - (k + 1)]'(by omega)) else 0
  have hBody : ∀ k, ∃ gB, DetB (spec := spec) w M p (o + 23) lb (Inv (k + 1)) gB (fun _ c' => Inv k c') (tB k) := by
    intro k; by_cases hk : k + 1 ≤ xs.length
    swap; · exact det_vac_of fun _ hc => hk hc.1
    set j := xs.length - (k + 1); have hj_lt : j < xs.length := by omega
    have htag1 := streamList_tag_bit BitCodec.encode xs hS_end hxs_eq (j + 1) (by omega)
    obtain ⟨gB, hgB⟩ := hElem m_in h_in j hj_lt hbody (fun t ht => (streamList_elem_bit BitCodec.encode xs [false] hS_end hxs_eq hj_lt ht).2) htag1.1
    exact ⟨gB, hgB.mono' (fun _ ⟨_, hR, hm, hh, _⟩ => ⟨hR, hm, hh⟩) (fun _ _ _ ⟨hR', hm', hh', hu3', hu4'⟩ =>
      ⟨by omega, by rwa [show xs.length - k = j + 1 by omega], hm', hh',
       by rw [hu3', htag1.2]; rcases Nat.eq_zero_or_pos k with rfl | hp
          · simp [show ¬ j + 1 < xs.length by omega]
          · simp [show k ≠ 0 by omega, show j + 1 < xs.length by omega], hu4'⟩) (by simp only [tB, hk, ↓reduceDIte, j]; omega)⟩
  obtain ⟨gLoop, hgLoop⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.eq u3 u4) Inv tB hbr hj
    (fun _ _ pc' hI => ⟨hI.1, readSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ _ ⟨_, _, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4])
    (fun _ _ _ ⟨_, _, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4]) hBody xs.length
  have hPost : DetB (spec := spec) w M p (o + (lb + 24)) 2 (Inv 0) (execs [.const u5 1, .bin .add xS xS u5])
      (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + ((xs.flatMap fun x => true :: BitCodec.encode x) ++ [false]).length) c' ∧
        c'.data.mem = m_in ∧ c'.data.regs regHp = h_in) 2 :=
    (stepXS1_det (spec := spec) (M := M) (o + (lb + 24)) dst hbPost fp hp0 a
      (S0 + (xs.flatMap fun x => true :: BitCodec.encode x).length) m0 q0 bs_all hw
      (fits_mono hfL (by simp only [List.length_append, List.length_singleton] at hS_end; omega))).mono'
      (fun _ ⟨_, hR, _⟩ => by simpa [Nat.sub_zero, List.take_length] using hR)
      (fun _ _ ⟨_, _, hm, hh, _⟩ ⟨hR', hm', hh'⟩ => ⟨by simpa [List.length_append, List.length_singleton, Nat.add_assoc] using hR', hm'.trans hm, hh'.trans hh⟩) le_rfl
  have hltv := loopTimeVar_list xs fTime fBound hfg xs.length le_rfl; simp only [Nat.sub_self, List.drop_zero] at hltv
  exact ⟨_, (det_chain_le (det_chain hInit hgLoop (ltot := lb + 24)) hPost (ltot := lb + 26) (ttot := 25 + (xs.map fBound).sum)
    (ht := by dsimp only [tB]; omega)).mono' (fun _ h => h)
    (fun _ _ ⟨_, hm0, hh0⟩ ⟨hR', hm', hh'⟩ _ => ⟨hR', hm'.trans hm0.symm, hh'.trans hh0.symm⟩) le_rfl⟩

@[expose] def CEpsReadInv {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (w dst fp hp0 a h_in S0 : Nat) (cEps : List Nat) (m0 m_in : Nat → Nat) (q0 : Nat)
    (bs_all : List Bool) (rem : Nat) (c : RAMCfg numRegs) : Prop :=
  let j := cEps.length - rem
  rem ≤ cEps.length ∧
  ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + ((cEps.take j).flatMap fun e => true :: BitCodec.encode e).length) c ∧
  c.data.regs regHp = h_in + 2 + 2 * j ∧ c.data.mem (hp0 + 16) = h_in ∧ c.data.mem (hp0 + 27) = j ∧
  c.data.regs u3 = (if rem = 0 then 0 else 1) ∧ c.data.regs u4 = 0 ∧
  (∃ e_los cells tail_slot, c.data.mem (hp0 + 28) = tail_slot ∧
    TailListInv w (@sEnc (atomicSig ℓ Pt) _) .nat (hp0 + 30) h_in (cEps.take j) e_los cells tail_slot (h_in + 2 + 2 * j) c.data.mem) ∧
  StageMod hp0 16 h_in m_in c.data.mem

set_option linter.unusedSimpArgs false in
theorem readCEpsStage_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o dst hp_lim : Nat) (hb : BlockAt p o (readCEpsStageCode dst o))
    (fp hp0 a S0 : Nat) (cEps : List Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (hw : 16 ≤ w)
    (hfcEps_len : Fits w cEps.length) (hfcEps : ∀ e ∈ cEps, Fits w e)
    (hS_end : S0 + (BitCodec.encode cEps).length ≤ bs_all.length)
    (hce_eq : ∀ t (ht : t < (BitCodec.encode cEps).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode cEps)[t]'ht)
    (hfL : Fits w bs_all.length) (hfh : Fits w (hp_lim + 2 + 2 * cEps.length + 1)) :
    ∃ g, DetB (spec := spec) w M p o 247
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode cEps).length) c' ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + (2 + 2 * cEps.length) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) (c'.data.regs regHp) c'.data.mem (.list .nat) cEps (c'.data.mem (hp0 + 16)) ∧
        StageMod hp0 16 (c.data.regs regHp) c.data.mem c'.data.mem)
      (75 + (cEps.map fun e => 39 * (bits e / 4) + 210).sum) := by
  have henc := encodeList_eq_flatMap cEps
  have hS_end' : S0 + ((cEps.flatMap fun e => true :: BitCodec.encode e) ++ [false]).length ≤ bs_all.length := by rwa [← henc]
  have hce_eq' : ∀ t (ht : t < ((cEps.flatMap fun e => true :: BitCodec.encode e) ++ [false]).length),
      bs_all[S0 + t]'(by omega) = ((cEps.flatMap fun e => true :: BitCodec.encode e) ++ [false])[t]'ht :=
    fun t ht => (hce_eq t (by rwa [henc])).trans (by congr 1)
  have hbInit := hb.left.left
  have hbFin : BlockAt p (o + 228) (cEpsFinishCode dst) := by simpa only [List.length_append, cEpsInitCode_length, cEpsLoop_length, Nat.add_assoc] using hb.right
  refine det_param_readSt_lim (fun m_in h_in hh_lim hfp_a ha_hp0 hhp0_h => ?_)
  have hd_fp : Fits w (fp + dst) := fits_mono hfh (by omega)
  have hfh0 : Fits w (hp0 + 30) := fits_mono hfh (by omega)
  have htag := fun j hj => streamList_tag_bit BitCodec.encode cEps hS_end' hce_eq' j hj
  obtain ⟨_, hIB⟩ := tailListInitBase_det (spec := spec) (M := M) o dst 16 27 28 hbInit.left fp hp0 a S0 h_in m0 m_in q0 bs_all hw (by omega) (by omega) (by omega) hd_fp hfh0 (fits_mono hfh (by omega)) hhp0_h
  have hS0_lt : S0 < bs_all.length := by simpa using (htag 0 (Nat.zero_le _)).1
  obtain ⟨_, hgChk0⟩ := skipTagCheck_det (spec := spec) (M := M) (o + 31) dst
    (by simpa only [List.length_append, cEpsAllocHdrCode_length, storeHp0OffCode_length, Nat.add_assoc] using hbInit.right)
    fp hp0 a S0 m0 q0 bs_all hw hS0_lt hfL (fits_mono hfh0 (by omega))
  have hgInit : DetB (spec := spec) w M p o 53
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in) _
      (fun _ c' => CEpsReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 cEps m0 m_in q0 bs_all cEps.length c') 53 :=
    (DetB.len_eq (len' := 53) (det_seq hIB hgChk0 (fun _ _ _ h => h.1)) rfl).mono' (fun _ h => h)
      (fun _ _ _ ⟨⟨_, hH0, hm0_i⟩, ⟨hR4, hm4, hu3, hu4, hk4⟩⟩ =>
        have hm := hm4.trans hm0_i
        have htag0 := (getElem_idx_eq bs_all (by simp) hS0_lt).trans (htag 0 (Nat.zero_le _)).2
        ⟨le_rfl, by simpa [Nat.sub_self] using hR4, by rw [hk4 regHp (by decide), hH0]; simp,
         by rw [hm]; upd_ne, by rw [hm, Nat.sub_self]; upd_ne,
         by rw [hu3, htag0]; rcases Nat.eq_zero_or_pos cEps.length with hz | hp
            · simp [hz]
            · simp [hp, Nat.ne_of_gt hp], hu4,
         ⟨[], [], h_in + 1, by rw [hm]; upd_ne, by simpa [Nat.sub_self] using tailListInv_init w (@sEnc (atomicSig ℓ Pt) _) .nat _ (by omega) (by omega)⟩,
         fun x hx h16 hsp => by rw [hm]; rcases hsp with hlt22 | hge30 <;> upd_ne⟩) le_rfl
  let oL := o + 53; let oB := oL + 1
  obtain ⟨hbr, hj, hbody⟩ := blockAt_while_parts (lb := 173) (by simpa only [cEpsInitCode_length, cEpsLoop, Nat.add_assoc] using hb.left.right) (cEpsBodyCode_length _ _)
  have hbSnoc : BlockAt p (oB + 109) (cEpsSnocCode dst) := by simpa only [List.length_append, List.length_cons, List.length_nil, readNatCode_length, Nat.add_assoc] using hbody.left.right
  let fCE : Nat → Nat := fun e => 39 * (bits e / 4) + 201
  let tBCE : Nat → Nat := fun k => if h : k + 1 ≤ cEps.length then fCE (cEps[cEps.length - (k + 1)]'(by omega)) else 0
  have hBody : ∀ k, ∃ gB, DetB (spec := spec) w M p oB 173
      (CEpsReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 cEps m0 m_in q0 bs_all (k + 1)) gB
      (fun _ c' => CEpsReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 cEps m0 m_in q0 bs_all k c') (tBCE k) := by
    intro k; by_cases hk : k + 1 ≤ cEps.length
    swap; · exact det_vac_of fun _ hc => hk hc.1
    set j := cEps.length - (k + 1)
    have hj_lt : j < cEps.length := by omega
    set e_j := cEps[j]'hj_lt
    let Pj := ((cEps.take j).flatMap fun e => true :: BitCodec.encode e).length
    let Pj1 := ((cEps.take (j + 1)).flatMap fun e => true :: BitCodec.encode e).length
    have hPj1_eq : Pj1 = Pj + 1 + (BitCodec.encode e_j).length := by simp only [Pj1, Pj, e_j, take_succ_flatMap _ cEps j hj_lt, List.length_append, List.length_cons]; omega
    have hPj1_le := take_flatMap_length_le (fun e => true :: BitCodec.encode e) cEps (j + 1)
    have hS_end_v : S0 + (cEps.flatMap fun e => true :: BitCodec.encode e).length + 1 ≤ bs_all.length := by rw [List.length_append, List.length_singleton] at hS_end'; omega
    let cell := h_in + 2 + 2 * j
    have hB1 := stepXS1_det (spec := spec) (M := M) oB dst hbody.left.left.left fp hp0 a (S0 + Pj) m0 q0 bs_all hw (fits_mono hfL (by omega))
    obtain ⟨_, hgNat⟩ := readNat_det (spec := spec) (M := M) (oB + 2) dst hbody.left.left.right fp hp0 a (S0 + Pj + 1) e_j m0 q0 bs_all hw
      (hfcEps e_j (List.getElem_mem hj_lt)) (by omega) (fun t ht => (streamList_elem_bit BitCodec.encode cEps [false] hS_end' hce_eq' hj_lt ht).2) hfL (fits_mono hfh0 (by omega))
    obtain ⟨_, hSL⟩ := load2Hp0_det (spec := spec) (M := M) (oB + 109) dst 28 27 xE xF hbSnoc.left.left.left fp hp0 a m0 q0 bs_all (S0 + Pj1) hw (by omega) (by omega) hd_fp hfh0
    have hSCore := det_rd_alloc (spec := spec) (M := M)
      (P := fun c => c.data.regs regHp = cell ∧ c.data.regs xD = e_j ∧ c.data.regs xE = c.data.mem (hp0 + 28) ∧
        c.data.regs xF = j ∧ h_in + 1 ≤ c.data.mem (hp0 + 28) ∧ c.data.mem (hp0 + 28) < cell)
      (Q := fun c c' => c'.data.regs regHp = cell + 2 ∧ c'.data.regs xE = cell + 1 ∧ c'.data.regs xF = j + 1 ∧
        c'.data.mem = Function.update (Function.update (Function.update c.data.mem cell e_j) (cell + 1) 0) (c.data.mem (hp0 + 28)) cell)
      cEpsSnocCoreCode 10 (by simpa [cEpsSnocCode, Nat.add_assoc] using hbSnoc.left.left.right) w dst fp hp0 a (S0 + Pj1) m0 q0 bs_all
      (fun _ _ ⟨hH, _, _, hxF, _, _⟩ => by gsafe [cEpsSnocCoreCode, hH, hxF]; exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), fits_mono hfh (by omega), fits_mono hfcEps_len (by omega), fits_mono hfh (by omega)⟩)
      (fun _ _ ⟨hH, _⟩ => by gsimp [cEpsSnocCoreCode, hH]; omega)
      (fun c _ ⟨hH, hxD, hxE, _, htl1, htl2⟩ x hx => by
        have hm : (execs cEpsSnocCoreCode c).data.mem = Function.update (Function.update (Function.update c.data.mem cell e_j) (cell + 1) 0) (c.data.mem (hp0 + 28)) cell := by gsimp [cEpsSnocCoreCode, hH, hxD, hxE]
        rw [hm]; upd_ne)
      (fun _ _ ⟨hH, hxD, hxE, hxF, _, _⟩ => ⟨by gsimp [cEpsSnocCoreCode, hH], by gsimp [cEpsSnocCoreCode, hH],
        by gsimp [cEpsSnocCoreCode, hxF], by gsimp [cEpsSnocCoreCode, hH, hxD, hxE]⟩)
    obtain ⟨_, hSS⟩ := store2Hp0_det (spec := spec) (M := M) (oB + 135) dst 28 27 xE xF
      (blockAt_pair (by simpa [cEpsSnocCode, Nat.add_assoc] using hbSnoc.left.right) (by simpa [cEpsSnocCode, Nat.add_assoc] using hbSnoc.right))
      fp hp0 a m0 q0 bs_all (S0 + Pj1) hw (by omega) (by omega) hd_fp hfh0
    obtain ⟨_, hgChk⟩ := skipTagCheck_det (spec := spec) (M := M) (oB + 151) dst
      (by simpa only [List.length_append, List.length_cons, List.length_nil, readNatCode_length, cEpsSnocCode_length, Nat.add_assoc] using hbody.right)
      fp hp0 a (S0 + Pj1) m0 q0 bs_all hw (htag (j + 1) (by omega)).1 hfL (fits_mono hfh0 (by omega))
    have hb12 := DetB.len_eq (len' := 109) (det_seq (det_pre hB1 (P' := CEpsReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 cEps m0 m_in q0 bs_all (k + 1)) fun _ h => h.2.1) hgNat (fun _ _ _ h => h.1)) rfl
    have hb123 := DetB.len_eq (len' := 125) (det_seq hb12 hSL (fun _ _ _ ⟨_, hR2, _⟩ => by simpa [hPj1_eq, Nat.add_assoc] using hR2)) rfl
    have hb1234 := DetB.len_eq (len' := 135) (det_seq hb123 hSCore
      (fun _ _ ⟨_, _, hH0, _, hm27, _, _, ⟨_, _, ts0, hm28, hInv0⟩, _⟩ ⟨⟨⟨_, hm1, hh1⟩, ⟨_, hm2, hh2, hxD2⟩⟩, ⟨hR3, hm3, hh3, hxE3, hxF3, hk3⟩⟩ =>
        have htl := tailListInv_tail_lt hInv0
        ⟨hR3, hh3.trans (hh2.trans (hh1.trans hH0)), (hk3 xD (by decide) (by decide) (by decide)).trans hxD2,
         by rw [hxE3, hm3], by rw [hxF3, hm2, hm1, hm27], by rw [hm3, hm2, hm1, hm28]; exact htl.1, by rw [hm3, hm2, hm1, hm28]; exact htl.2⟩)) rfl
    have hb12345 := DetB.len_eq (len' := 151) (det_seq hb1234 hSS (fun _ _ _ ⟨_, h⟩ => h.1)) rfl
    have hAllB := DetB.len_eq (len' := 173) (det_seq hb12345 hgChk (fun _ _ _ ⟨_, h⟩ => h.1)) rfl
    refine ⟨_, hAllB.mono' (fun _ h => h)
      (fun c _ ⟨_, _, _, hm16_0, _, _, _, ⟨e_los0, cells0, ts0, hm28_0, hInv0⟩, hmod0⟩
        ⟨⟨⟨⟨⟨⟨_, hm1, _⟩, ⟨_, hm2, _⟩⟩, ⟨_, hm3, _⟩⟩, ⟨_, hH4, hxE4, hxF4, hm4⟩⟩, ⟨_, hm5, hH5, _⟩⟩, ⟨hR6, hm6, hu3_6, hu4_6, hk6⟩⟩ => ?_)
      (by simp only [tBCE, hk, ↓reduceDIte, fCE, e_j, j]; omega)⟩
    obtain ⟨htl1, htl2⟩ := tailListInv_tail_lt hInv0
    have hmem_f := hm6.trans hm5; rw [hm4, hm3.trans (hm2.trans hm1), hm28_0, hxE4, hxF4] at hmem_f
    have hj_next : cEps.length - k = j + 1 := by omega
    have htake_next : cEps.take (j + 1) = cEps.take j ++ [e_j] := by rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some]
    refine ⟨by omega, hj_next ▸ hR6, by rw [hk6 regHp (by decide), hH5, hH4, hj_next]; omega,
      by rw [hmem_f]; upd_ne; exact hm16_0, by rw [hmem_f, hj_next]; upd_ne,
      by rw [hu3_6, (htag (j + 1) (by omega)).2]; rcases Nat.eq_zero_or_pos k with rfl | hp
         · simp [show ¬ j + 1 < cEps.length by omega]
         · simp [show k ≠ 0 by omega, show j + 1 < cEps.length by omega], hu4_6,
      ⟨e_los0 ++ [cell], cells0 ++ [cell], cell + 1, by rw [hmem_f]; upd_ne,
        by rw [hj_next, htake_next, show h_in + 2 + 2 * (j + 1) = cell + 2 by omega]
           exact tailListInv_snoc hInv0 le_rfl ⟨rfl, hfcEps e_j (List.getElem_mem hj_lt)⟩
             (by rw [hmem_f]; upd_ne) (by rw [hmem_f]; upd_ne)
             (fun x _ _ hne_ts => by rw [hmem_f]; repeat (first | rw [Function.update_of_ne hne_ts] | rw [Function.update_of_ne (by omega)]))⟩,
      fun x hx h16 hsp => by rw [hmem_f]; rcases hsp with hlt22 | hge30 <;> (upd_ne; exact hmod0 x hx h16 (by omega))⟩
  obtain ⟨gLoop, hgLoop⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.eq u3 u4)
    (CEpsReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 cEps m0 m_in q0 bs_all) tBCE hbr hj
    (fun _ _ pc' hI => ⟨hI.1, readSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ _ ⟨_, _, _, _, _, hu3, hu4, _⟩ => by simp [condHolds, hu3, hu4])
    (fun _ _ _ ⟨_, _, _, _, _, hu3, hu4, _⟩ => by simp [condHolds, hu3, hu4]) hBody cEps.length
  have hFS := stepXS1_det (spec := spec) (M := M) (o + 228) dst hbFin.left.left.left fp hp0 a
    (S0 + (cEps.flatMap fun e => true :: BitCodec.encode e).length) m0 q0 bs_all hw (fits_mono hfL (by rw [henc, List.length_append, List.length_singleton] at hS_end; omega))
  obtain ⟨_, hFC⟩ := tailListFinishCore_det (spec := spec) (M := M) (o + 230) dst 16 27
    (blockAt_pair (blockAt_pair (by simpa [cEpsFinishCode] using hbFin.left.left.right) (by simpa [cEpsFinishCode, Nat.add_assoc] using hbFin.left.right))
      (by simpa [cEpsFinishCode, Nat.add_assoc] using hbFin.right))
    fp hp0 a (S0 + (BitCodec.encode cEps).length) h_in cEps.length m0 q0 bs_all hw (by omega) (by omega) hd_fp hfh0 hhp0_h
  have hgFin : DetB (spec := spec) w M p (o + 228) 19
      (CEpsReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 cEps m0 m_in q0 bs_all 0) _
      (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode cEps).length) c' ∧
        c'.data.regs regHp = h_in + 2 + 2 * cEps.length ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) (c'.data.regs regHp) c'.data.mem (.list .nat) cEps (c'.data.mem (hp0 + 16)) ∧
        StageMod hp0 16 h_in m_in c'.data.mem) 19 :=
    (DetB.len_eq (len' := 19) (det_seq (det_pre hFS fun _ h => by simpa [Nat.sub_zero, List.take_length] using h.2.1) hFC
      (fun _ _ ⟨_, _, _, hm16, hm27, _⟩ ⟨hR1, hm1, _⟩ =>
        ⟨by simpa [henc, List.length_append, List.length_singleton, Nat.add_assoc] using hR1, (congrFun hm1 _).trans hm16, by rw [hm1, hm27]; simp⟩)) rfl).mono'
      (fun _ h => h) (fun _ _ ⟨_, _, hH0, hm16_0, _, _, _, ⟨_, _, _, _, hInv0⟩, hmod0⟩ ⟨⟨_, hm1, hH1⟩, ⟨hR_f, hH_f, hm_f⟩⟩ => by
        simp only [Nat.sub_zero, List.take_length] at hH0 hInv0
        have hH_tot := hH_f.trans (hH1.trans hH0)
        refine ⟨hR_f, hH_tot, ?_, fun x hx h16 hsp => by rw [hm_f, Function.update_of_ne (by omega), hm1]; exact hmod0 x hx h16 hsp⟩
        rw [hm_f, Function.update_of_ne (by omega), hm1, hm16_0, hH_tot]
        exact tailListInv_finish hInv0 hfcEps_len (by rw [Function.update_self]) (fun x hne => by rw [Function.update_of_ne hne])) le_rfl
  have hltv := loopTimeVar_list cEps fCE (fun e => 39 * (bits e / 4) + 210) (fun _ => by simp only [fCE]; omega) cEps.length le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hltv
  exact ⟨_, (det_chain_le (det_chain hgInit hgLoop (ltot := 228)) hgFin (ltot := 247)
    (ttot := 75 + (cEps.map fun e => 39 * (bits e / 4) + 210).sum) (ht := by dsimp only [tBCE]; omega)).mono'
    (fun _ h => h) (fun _ _ ⟨_, hm0, hh0⟩ ⟨hR_f, hH_f, hRepr_f, hmod_f⟩ =>
      ⟨hR_f, by rw [hH_f, hh0]; omega, by rw [hH_f, hh0]; omega, hRepr_f, by rw [hh0, hm0]; exact hmod_f⟩) le_rfl⟩

end SplitStageCEps


/-! ## 8. Stage 8: `readRcsStageCode` (`rcs.take 5` → `hp0 + 20` + `skipRcTailCode`, `936` instrs) -/

section SplitStageRcs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

@[expose] def evalChainKey (ck : ChainKey) : BitVec 256 × BitVec 32 := (ck.key, ck.index)
@[expose] def evalMk (mk : MessageKeyGenerator) : BitVec 256 × BitVec 32 := (bytesToKey32 mk.seed, mk.counter)

@[expose] def evalRecvChain {ℓ : Nat} {Pt : Type} (rc : ReceiverChain) :
    (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote :=
  (rc.senderRatchetKey, (rc.chainKey.map evalChainKey, rc.messageKeys.map evalMk))

/-! ### 8.1 `readCkOptCode`: `ck? : Option ChainKey` → `hp0 + 25` (`170` instrs) -/

@[expose] def ckAllocCode : List (RAMInstr numRegs) :=
  [.const u4 1, .copy u1 regHp, .store u1 xD, .bin .add u2 u1 u4, .store u2 xF,
   .bin .add u3 u2 u4, .store u3 u1, .bin .add regHp u3 u4]

@[expose] def ckSomeBuildCode (dst oS : Nat) : List (RAMInstr numRegs) :=
  readRawToSpineCode 8 dst 29 oS ++ readRawBlobCode 5 (oS + 64) ++ loadHp0OffCode dst xD 29 ++ ckAllocCode

@[expose] def readCkOptCode (dst o : Nat) : List (RAMInstr numRegs) :=
  readBitCode ++ [.const u4 0] ++
    (.branch (.eq u3 u4) (o + 161) :: ckSomeBuildCode dst (o + 24) ++ .jump (o + 162) :: [.const u3 0]) ++
    storeHp0OffCode dst u3 25

@[simp] theorem ckAllocCode_length : ckAllocCode.length = 8 := rfl
@[simp] theorem ckSomeBuildCode_length (dst oS : Nat) : (ckSomeBuildCode dst oS).length = 136 := by simp [ckSomeBuildCode]
@[simp] theorem readCkOptCode_length (dst o : Nat) : (readCkOptCode dst o).length = 170 := by simp [readCkOptCode]

set_option linter.unusedSimpArgs false in
private theorem readCkOpt_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o dst hp_lim : Nat) (hb : BlockAt p o (readCkOptCode dst o))
    (fp hp0 a S0 : Nat) (ck? : Option ChainKey) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (hw : 16 ≤ w)
    (hS_end : S0 + (BitCodec.encode ck?).length ≤ bs_all.length)
    (hck_eq : ∀ t (ht : t < (BitCodec.encode ck?).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode ck?)[t]'ht)
    (hfL : Fits w bs_all.length) (hfh : Fits w (hp_lim + 24)) :
    ∃ g, DetB (spec := spec) w M p o 170
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode ck?).length) c' ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + 23 ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (c.data.regs regHp) (c'.data.regs regHp) c'.data.mem
          (.opt (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))) (ck?.map evalChainKey) (c'.data.mem (hp0 + 25)) ∧
        (∀ x, x < c.data.regs regHp → x ≠ hp0 + 25 → x ≠ hp0 + 29 → c'.data.mem x = c.data.mem x)) 1605 := by
  have hwf32 := wordsFor_32_le hw; have hwf256 := wordsFor_256_le hw
  exact readOptStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt)
    o dst hp_lim 136 25 23 1566 1605 (ckSomeBuildCode dst (o + 24)) (ckSomeBuildCode_length _ _) hb
    fp hp0 a S0 ck? m0 q0 bs_all hw (by omega) (by omega) hS_end hck_eq hfL (fits_mono hfh (by omega))
    (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt))) evalChainKey id (fun _ h => by dsimp only [id]; omega)
    (fun h_in m_in m => ∀ x, x < h_in → x ≠ hp0 + 25 → x ≠ hp0 + 29 → m x = m_in x)
    (fun _ _ _ _ _ hF x hx h25 h29 => by rw [Function.update_of_ne h25]; exact hF x hx h25 h29)
    (fun _ _ _ _ _ _ => rfl)
    (fun ck m_in h_in hh_lim hfp_a ha_hp0 hhp0_h hopt hbSome hck_body0 => by
      set k_bv := ck.key; set idx := ck.index
      have hlen_kbv : (BitCodec.encode k_bv).length = 256 := encode_bv_length k_bv
      have hlen_idx : (BitCodec.encode idx).length = 32 := encode_bv_length idx
      have hlen_ck : (BitCodec.encode ck).length = 288 := by change (BitCodec.encode k_bv ++ BitCodec.encode idx).length = 288; simp [hlen_kbv, hlen_idx]
      have hlen_opt : (BitCodec.encode ck?).length = 289 := by rw [hopt]; change (true :: BitCodec.encode ck).length = _; simp [hlen_ck]
      let oS := o + 24; let h1 := h_in + (1 + wordsFor w 256); let h2 := h1 + (1 + wordsFor w 32)
      obtain ⟨_, hg1⟩ := readRawToSlot_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt)
        oS 8 dst 29 32 h_in .bv256 k_bv hbSome.left.left.left fp hp0 a (S0 + 1) m0 q0 bs_all (BitCodec.encode k_bv) hw
        (by omega) le_rfl (by decide) (by omega) rfl hlen_kbv (by omega)
        (fun t ht => by
          symm; have hb' : bs_all[S0 + 1 + t]'(by omega) = (BitCodec.encode k_bv ++ BitCodec.encode idx)[t]'(by simp [hlen_kbv, hlen_idx]; omega) :=
            (hck_body0 t (by omega)).trans (by congr 1)
          rw [hb', List.getElem_append_left (by rw [hlen_kbv]; omega)])
        hfL (fits_mono hfh (by simp only [Nat.reduceMul]; omega))
      obtain ⟨_, hg2⟩ := readRawBlob_det (spec := spec) (M := M) 5 (oS + 64) dst
        (by simpa only [readRawToSpineCode_length] using hbSome.left.left.right) fp hp0 a h1 (S0 + 257) 4 m0 q0 bs_all (BitCodec.encode idx) hw
        (by omega) (by decide) (by omega) hlen_idx (by omega)
        (fun t ht => by
          symm; have hb' : bs_all[S0 + 257 + t]'(by omega) = (BitCodec.encode k_bv ++ BitCodec.encode idx)[256 + t]'(by simp [hlen_kbv, hlen_idx]; omega) :=
            ((getElem_idx_eq bs_all (by omega) (by omega)).trans (hck_body0 (256 + t) (by omega))).trans (by congr 1)
          rw [hb', List.getElem_append_right (by rw [hlen_kbv]; omega)]; simp [hlen_kbv])
        hfL (fits_mono hfh (by dsimp only [h1]; simp only [Nat.reduceMul]; omega))
      have hLd := loadHp0Off_det (spec := spec) (M := M) (oS + 120) dst 29 xD
        (by simpa only [List.length_append, readRawToSpineCode_length, readRawBlobCode_length, Nat.add_assoc] using hbSome.left.right)
        fp hp0 a m0 q0 bs_all (S0 + 289) hw (by omega) (fits_mono hfh (by omega)) (fits_mono hfh (by omega))
      have hAl := det_rd_alloc (spec := spec) (M := M)
        (P := fun c => c.data.regs regHp = h2 ∧ c.data.regs xD = h_in ∧ c.data.regs xF = h1 ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) h_in h2 c.data.mem (.base .bv256) k_bv h_in ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) h_in h2 c.data.mem (.base .u32) idx h1)
        (Q := fun c c' => c'.data.regs regHp = h2 + 3 ∧ c'.data.regs u3 = h2 + 2 ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) h_in (h2 + 3) c'.data.mem
            (.opt (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))) (some (evalChainKey ck)) (h2 + 2) ∧
          AgreeOn 0 h2 c.data.mem c'.data.mem)
        ckAllocCode 8 (by simpa only [List.length_append, readRawToSpineCode_length, readRawBlobCode_length, loadHp0OffCode_length, Nat.add_assoc] using hbSome.right)
        w dst fp hp0 a (S0 + 289) m0 q0 bs_all
        (fun _ _ ⟨hH, _⟩ => by gsafe [ckAllocCode, hH]; exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh (by omega), fits_mono hfh (by omega), fits_mono hfh (by omega)⟩)
        (fun _ _ ⟨hH, _⟩ => by gsimp [ckAllocCode, hH]; omega)
        (fun c _ ⟨hH, hxD, hxF, _⟩ x hx => by
          have hm : (execs ckAllocCode c).data.mem = Function.update (Function.update (Function.update c.data.mem h2 h_in) (h2 + 1) h1) (h2 + 2) h2 := by
            gsimp [ckAllocCode, hH, hxD, hxF]
          rw [hm]; upd_ne)
        (fun c _ ⟨hH, hxD, hxF, hRk, hRidx⟩ => by
          have hm : (execs ckAllocCode c).data.mem = Function.update (Function.update (Function.update c.data.mem h2 h_in) (h2 + 1) h1) (h2 + 2) h2 := by
            gsimp [ckAllocCode, hH, hxD, hxF]
          have hag : AgreeOn 0 h2 c.data.mem (execs ckAllocCode c).data.mem := fun x _ hx2 => by rw [hm]; upd_ne
          refine ⟨by gsimp [ckAllocCode, hH], by gsimp [ckAllocCode, hH], ⟨by omega, by omega, by omega, ?_⟩, hag⟩
          rw [hm, Function.update_self]
          exact ⟨by omega, by omega, by omega,
            by upd_ne; rw [← hm]; exact Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) (hag.mono (Nat.zero_le _) le_rfl) (by omega) (.base .bv256) k_bv h_in hRk,
            by upd_ne; rw [← hm]; exact Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) (hag.mono (Nat.zero_le _) le_rfl) (by omega) (.base .u32) idx h1 hRidx⟩)
      have hs1' := hg1.mono' (Pre' := fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 1) c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in)
        (Q' := fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 257) c' ∧ c'.data.regs regHp = h1 ∧ c'.data.mem (hp0 + 29) = h_in ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) h_in h1 c'.data.mem (.base .bv256) k_bv h_in ∧ ∀ x, x < h_in → x ≠ hp0 + 29 → c'.data.mem x = m_in x)
        (fun _ ⟨hR0, _, hh⟩ => ⟨hR0, le_of_eq hh⟩)
        (fun c _ ⟨_, hm, hh⟩ ⟨hR1, hH1, hm29, hRk, hk1⟩ =>
          have h1e : c.data.regs regHp + 1 + wordsFor w (8 * 32) = h1 := by rw [hh]; dsimp only [h1]; simp only [Nat.reduceMul]; omega
          ⟨by simpa [show S0 + 1 + 8 * 32 = S0 + 257 by omega] using hR1, hH1.trans h1e, hm29.trans hh,
           by rw [hH1, h1e, hh] at hRk; exact hRk, fun x hx hne => (hk1 x (by omega) hne).trans (congrFun hm x)⟩) le_rfl
      have hs12 : DetB (spec := spec) w M p oS 120 _ _
          (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + 289) c' ∧ c'.data.regs regHp = h2 ∧ c'.data.regs xF = h1 ∧
            c'.data.mem (hp0 + 29) = h_in ∧ Repr w (@sEnc (atomicSig ℓ Pt) _) h_in h2 c'.data.mem (.base .bv256) k_bv h_in ∧
            Repr w (@sEnc (atomicSig ℓ Pt) _) h_in h2 c'.data.mem (.base .u32) idx h1 ∧ ∀ x, x < h_in → x ≠ hp0 + 29 → c'.data.mem x = m_in x) 1550 :=
        (DetB.len_eq (len' := 120) (det_seq hs1' hg2 (fun _ _ _ ⟨hR1, hH1, _⟩ => ⟨hR1, hH1⟩)) rfl).mono' (fun _ h => h)
          (fun _ _ _ ⟨⟨_, _, hm29, hRk, hk1⟩, ⟨hR2, hH2, hxF2, ⟨hm_hdr2, _, hbd2, hunp2⟩, hag2⟩⟩ =>
            have hH2' : h1 + 1 + wordsFor w (8 * 4) = h2 := by dsimp only [h2]; simp only [Nat.reduceMul, Nat.add_assoc]
            ⟨by simpa [show S0 + 257 + 8 * 4 = S0 + 289 by omega] using hR2, hH2.trans hH2', hxF2,
             (hag2 (hp0 + 29) (Nat.zero_le _) (by omega)).trans hm29,
             Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) (hag2.mono (Nat.zero_le _) le_rfl) (Nat.le_add_right _ _) _ _ _ hRk,
             ⟨by omega, by change Fits w (BitCodec.encode idx).length; rw [hlen_idx]; exact fits_two_pow_le hw (by norm_num),
              ⟨hm_hdr2, Nat.le_add_right _ _, by change h1 + 1 + wordsFor w (BitCodec.encode idx).length ≤ h2; rw [← hH2', ← hH2]; exact hbd2, hunp2⟩⟩,
             fun x hx h29 => (hag2 x (Nat.zero_le _) (by omega)).trans (hk1 x hx h29)⟩) (by decide)
      have hs123 := DetB.len_eq (len' := 128) (det_seq hs12 hLd (fun _ _ _ h => h.1)) rfl
      have hsAll := DetB.len_eq (len' := 136) (det_seq hs123 hAl
        (fun _ _ _ ⟨⟨_, hH2, hxF2, hm29, hRk, hRidx, _⟩, ⟨hR3, hm3, hH3, hxD3, hk3⟩⟩ =>
          ⟨hR3, hH3.trans hH2, hxD3.trans hm29, (hk3 xF (by decide) (by decide)).trans hxF2, hm3 ▸ hRk, hm3 ▸ hRidx⟩)) rfl
      exact ⟨_, hsAll.mono' (fun _ h => h) (fun _ _ _ ⟨⟨⟨_, _, _, _, _, _, hk12⟩, ⟨_, hm3, _⟩⟩, ⟨hR4, hH4, hu3, hRepr4, hag4⟩⟩ =>
        ⟨by simpa [hlen_ck, Nat.add_assoc] using hR4, by rw [hH4]; omega, by rw [hH4]; omega, by rw [hH4, hu3]; exact hRepr4,
         fun x hx _ h29 => (hag4 x (Nat.zero_le _) (by omega)).trans ((congrFun hm3 x).trans (hk12 x hx h29))⟩) (by decide)⟩)

/-! ### 8.2 `readMksCode`: `mks : List MessageKeyGenerator` → `hp0 + 26` (`325` instrs) -/

@[expose] def mksStride (w : Nat) : Nat := (1 + wordsFor w 256) + (1 + wordsFor w 32) + 4

private theorem mksStride_le {w : Nat} (hw : 16 ≤ w) : mksStride w ≤ 24 := by
  have := wordsFor_256_le hw; have := wordsFor_32_le hw; unfold mksStride; omega

@[expose] def mksSnocCoreCode : List (RAMInstr numRegs) :=
  [.const u4 1, .const u3 0, .copy u1 regHp, .store u1 xD, .bin .add u2 u1 u4, .store u2 xF,
   .bin .add u2 u2 u4, .store u2 u1, .store xE u2, .bin .add xE u2 u4, .store xE u3,
   .bin .add regHp xE u4, .bin .add xP xP u4]

@[expose] def mksSnocCode (dst : Nat) : List (RAMInstr numRegs) :=
  loadHp0OffCode dst xD 29 ++ loadHp0OffCode dst xE 28 ++ loadHp0OffCode dst xP 27 ++
  mksSnocCoreCode ++ storeHp0OffCode dst xE 28 ++ storeHp0OffCode dst xP 27

@[expose] def mksInitCode (dst : Nat) : List (RAMInstr numRegs) :=
  cEpsAllocHdrCode ++ storeHp0OffCode dst u3 26 ++ storeHp0OffCode dst xE 27 ++ storeHp0OffCode dst xD 28 ++ skipTagCheckCode

@[expose] def mksBodyCode (dst oB : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xS xS u5] ++ readSeedKeyCode (oB + 2) ++ storeHp0OffCode dst xF 29 ++
  readRawBlobCode 5 (oB + 120) ++ mksSnocCode dst ++ skipTagCheckCode

@[expose] def mksLoop (dst oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oL + 253) :: mksBodyCode dst (oL + 1) ++ [.jump oL]

@[expose] def mksFinishCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xS xS u5] ++ loadHp0OffCode dst xD 26 ++ loadHp0OffCode dst xE 27 ++ [.store xD xE]

@[expose] def readMksCode (dst o : Nat) : List (RAMInstr numRegs) :=
  mksInitCode dst ++ mksLoop dst (o + 53) ++ mksFinishCode dst

@[simp] theorem mksSnocCoreCode_length : mksSnocCoreCode.length = 13 := rfl
@[simp] theorem mksSnocCode_length (dst : Nat) : (mksSnocCode dst).length = 53 := by simp [mksSnocCode]
@[simp] theorem mksInitCode_length (dst : Nat) : (mksInitCode dst).length = 53 := by simp [mksInitCode]
@[simp] theorem mksBodyCode_length (dst oB : Nat) : (mksBodyCode dst oB).length = 251 := by simp [mksBodyCode]
@[simp] theorem mksLoop_length (dst oL : Nat) : (mksLoop dst oL).length = 253 := by simp [mksLoop]
@[simp] theorem mksFinishCode_length (dst : Nat) : (mksFinishCode dst).length = 19 := by simp [mksFinishCode]
@[simp] theorem readMksCode_length (dst o : Nat) : (readMksCode dst o).length = 325 := by simp [readMksCode]

@[expose] def MksReadInv {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (w dst fp hp0 a h_in S0 : Nat) (mks : List MessageKeyGenerator) (m0 m_in : Nat → Nat)
    (q0 : Nat) (bs_all : List Bool) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let j := mks.length - k
  k ≤ mks.length ∧ ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + ((mks.take j).flatMap fun mk => true :: BitCodec.encode mk).length) c ∧
  c.data.regs regHp = h_in + 2 + j * mksStride w ∧ c.data.mem (hp0 + 26) = h_in ∧ c.data.mem (hp0 + 27) = j ∧
  c.data.regs u3 = (if k = 0 then 0 else 1) ∧ c.data.regs u4 = 0 ∧
  (∃ e_los cells tail_slot, c.data.mem (hp0 + 28) = tail_slot ∧
    TailListInv w (@sEnc (atomicSig ℓ Pt) _) (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))
      h_in h_in ((mks.take j).map evalMk) e_los cells tail_slot (h_in + 2 + j * mksStride w) c.data.mem) ∧
  (∀ x, x < h_in → x ≠ hp0 + 26 → x ≠ hp0 + 27 → x ≠ hp0 + 28 → x ≠ hp0 + 29 → c.data.mem x = m_in x)

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem readMks_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o dst hp_lim : Nat) (hb : BlockAt p o (readMksCode dst o))
    (fp hp0 a S0 : Nat) (mks : List MessageKeyGenerator) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (hw : 16 ≤ w)
    (hfmks_len : Fits w mks.length) (hS_end : S0 + (BitCodec.encode mks).length ≤ bs_all.length)
    (hmks_eq : ∀ t (ht : t < (BitCodec.encode mks).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode mks)[t]'ht)
    (hfL : Fits w bs_all.length) (hfh : Fits w (hp_lim + 2 + mks.length * mksStride w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 325
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode mks).length) c' ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + (2 + mks.length * mksStride w) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (c.data.regs regHp) (c'.data.regs regHp) c'.data.mem
          (.list (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))) (mks.map evalMk) (c'.data.mem (hp0 + 26)) ∧
        (∀ x, x < c.data.regs regHp → x ≠ hp0 + 26 → x ≠ hp0 + 27 → x ≠ hp0 + 28 → x ≠ hp0 + 29 → c'.data.mem x = c.data.mem x))
      (90 + (mks.map fun mk => 1800 + 26 * mk.seed.length).sum) := by
  have henc := encodeList_eq_flatMap mks
  have hS_end' : S0 + ((mks.flatMap fun mk => true :: BitCodec.encode mk) ++ [false]).length ≤ bs_all.length := by rwa [← henc]
  have hmks_eq' : ∀ t (ht : t < ((mks.flatMap fun mk => true :: BitCodec.encode mk) ++ [false]).length),
      bs_all[S0 + t]'(by omega) = ((mks.flatMap fun mk => true :: BitCodec.encode mk) ++ [false])[t]'ht :=
    fun t ht => (hmks_eq t (by rwa [henc])).trans (by congr 1)
  have hbInit := hb.left.left
  have hbFin : BlockAt p (o + 306) (mksFinishCode dst) := by simpa only [List.length_append, mksInitCode_length, mksLoop_length, Nat.add_assoc] using hb.right
  refine det_param_readSt_lim (fun m_in h_in hh_lim hfp_a ha_hp0 hhp0_h => ?_)
  have hd_fp : Fits w (fp + dst) := fits_mono hfh (by omega)
  have hfh0 : Fits w (hp0 + 30) := fits_mono hfh (by omega)
  have htag := fun j hj => streamList_tag_bit BitCodec.encode mks hS_end' hmks_eq' j hj
  obtain ⟨_, hIB⟩ := tailListInitBase_det (spec := spec) (M := M) o dst 26 27 28 hbInit.left fp hp0 a S0 h_in m0 m_in q0 bs_all hw (by omega) (by omega) (by omega) hd_fp hfh0 (fits_mono hfh (by omega)) hhp0_h
  have hS0_lt : S0 < bs_all.length := by simpa using (htag 0 (Nat.zero_le _)).1
  obtain ⟨_, hgChk0⟩ := skipTagCheck_det (spec := spec) (M := M) (o + 31) dst
    (by simpa only [List.length_append, cEpsAllocHdrCode_length, storeHp0OffCode_length, Nat.add_assoc] using hbInit.right)
    fp hp0 a S0 m0 q0 bs_all hw hS0_lt hfL (fits_mono hfh0 (by omega))
  have hgInit : DetB (spec := spec) w M p o 53
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in) _
      (fun _ c' => MksReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 mks m0 m_in q0 bs_all mks.length c') 53 :=
    (DetB.len_eq (len' := 53) (det_seq hIB hgChk0 (fun _ _ _ h => h.1)) rfl).mono' (fun _ h => h)
      (fun _ _ _ ⟨⟨_, hH0, hm0_i⟩, ⟨hR4, hm4, hu3, hu4, hk4⟩⟩ =>
        have hm := hm4.trans hm0_i; have htag0 := (getElem_idx_eq bs_all (by simp) hS0_lt).trans (htag 0 (Nat.zero_le _)).2
        ⟨le_rfl, by simpa [Nat.sub_self] using hR4, by rw [hk4 regHp (by decide), hH0]; simp,
         by rw [hm]; upd_ne, by rw [hm, Nat.sub_self]; upd_ne,
         by rw [hu3, htag0]; rcases Nat.eq_zero_or_pos mks.length with hz | hp
            · simp [hz]
            · simp [hp, Nat.ne_of_gt hp], hu4,
         ⟨[], [], h_in + 1, by rw [hm]; upd_ne, by simpa [Nat.sub_self] using tailListInv_init w (@sEnc (atomicSig ℓ Pt) _) _ _ (by omega) le_rfl⟩,
         fun x hx h26 h27 h28 _ => by rw [hm]; repeat (first | rw [Function.update_of_ne h28] | rw [Function.update_of_ne h27] | rw [Function.update_of_ne h26] | rw [Function.update_of_ne (by omega)])⟩) le_rfl
  let oL := o + 53; let oB := oL + 1
  obtain ⟨hbr, hj, hbody⟩ := blockAt_while_parts (lb := 251) (by simpa only [mksInitCode_length, mksLoop, Nat.add_assoc] using hb.left.right) (mksBodyCode_length _ _)
  have hbSnoc : BlockAt p (oB + 176) (mksSnocCode dst) := by
    simpa only [List.length_append, List.length_cons, List.length_nil, readSeedKeyCode_length, storeHp0OffCode_length, readRawBlobCode_length, Nat.add_assoc] using hbody.left.right
  let fMK : MessageKeyGenerator → Nat := fun mk => 1718 + 26 * mk.seed.length
  let tBMK : Nat → Nat := fun k => if h : k + 1 ≤ mks.length then fMK (mks[mks.length - (k + 1)]'(by omega)) else 0
  have hBody : ∀ k, ∃ gB, DetB (spec := spec) w M p oB 251
      (MksReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 mks m0 m_in q0 bs_all (k + 1)) gB
      (fun _ c' => MksReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 mks m0 m_in q0 bs_all k c') (tBMK k) := by
    intro k; by_cases hk : k + 1 ≤ mks.length
    swap; · exact det_vac_of fun _ hc => hk hc.1
    set j := mks.length - (k + 1)
    have hj_lt : j < mks.length := by omega
    set mk_j := mks[j]'hj_lt
    have hlen_seed := encode_bytes_len mk_j.seed; have hlen_ctr := encode_bv_length mk_j.counter
    have hlen_mkj : (BitCodec.encode mk_j).length = 9 * mk_j.seed.length + 33 := by
      change (BitCodec.encode mk_j.seed ++ BitCodec.encode mk_j.counter).length = _; rw [List.length_append, hlen_seed, hlen_ctr]
    let Pj := ((mks.take j).flatMap fun mk => true :: BitCodec.encode mk).length
    let Pj1 := ((mks.take (j + 1)).flatMap fun mk => true :: BitCodec.encode mk).length
    have hPj1_eq : Pj1 = Pj + 1 + (BitCodec.encode mk_j).length := by simp only [Pj1, Pj, mk_j, take_succ_flatMap _ mks j hj_lt, List.length_append, List.length_cons]; omega
    have hPj1_le := take_flatMap_length_le (fun mk => true :: BitCodec.encode mk) mks (j + 1)
    have hS_end_v : S0 + (mks.flatMap fun mk => true :: BitCodec.encode mk).length + 1 ≤ bs_all.length := by rw [List.length_append, List.length_singleton] at hS_end'; omega
    have hmk_str : ∀ t (ht : t < (BitCodec.encode mk_j).length), bs_all[S0 + Pj + 1 + t]'(by omega) = (BitCodec.encode mk_j)[t]'ht :=
      fun t ht => (streamList_elem_bit BitCodec.encode mks [false] hS_end' hmks_eq' hj_lt ht).2
    let h0 := h_in + 2 + j * mksStride w; let h1 := h0 + 1 + wordsFor w 256; let h2 := h1 + 1 + wordsFor w 32
    have hh2_end : h2 + 4 = h_in + 2 + (j + 1) * mksStride w := by simp only [h2, h1, h0, mksStride, Nat.add_mul, one_mul]; omega
    have hj_mul : (j + 1) * mksStride w ≤ mks.length * mksStride w := Nat.mul_le_mul_right _ hj_lt
    have hB1 := stepXS1_det (spec := spec) (M := M) oB dst hbody.left.left.left.left.left fp hp0 a (S0 + Pj) m0 q0 bs_all hw (fits_mono hfL (by omega))
    obtain ⟨gSeed, hgSeed⟩ := readSeedKey_det (spec := spec) (M := M) (oB + 2) dst hbody.left.left.left.left.right fp hp0 a h0 (S0 + Pj + 1) mk_j.seed m0 q0 bs_all hw (by omega)
      (fun t ht => by
        have hb' : bs_all[S0 + Pj + 1 + t]'(by omega) = (BitCodec.encode mk_j.seed ++ BitCodec.encode mk_j.counter)[t]'(by rw [List.length_append, hlen_seed, hlen_ctr]; omega) := hmk_str t (by omega)
        exact hb'.trans (List.getElem_append_left (by rw [hlen_seed]; exact ht)))
      hfL (fits_mono hfh (by dsimp only [h2, h1] at hh2_end ⊢; omega))
    have hBS29 := storeHp0Off_det (spec := spec) (M := M) (oB + 112) dst 29 xF
      (by simpa only [List.length_append, List.length_cons, List.length_nil, readSeedKeyCode_length, Nat.add_assoc] using hbody.left.left.left.right)
      fp hp0 a m0 q0 bs_all (S0 + Pj + 1 + (9 * mk_j.seed.length + 1)) hw (by omega) hd_fp hfh0
    obtain ⟨gCtr, hgCtr⟩ := readRawBlob_det (spec := spec) (M := M) 5 (oB + 120) dst
      (by simpa only [List.length_append, List.length_cons, List.length_nil, readSeedKeyCode_length, storeHp0OffCode_length, Nat.add_assoc] using hbody.left.left.right)
      fp hp0 a h1 (S0 + Pj + 1 + (9 * mk_j.seed.length + 1)) 4 m0 q0 bs_all (BitCodec.encode mk_j.counter) hw (by omega) (by decide) (by omega) hlen_ctr (by omega)
      (fun t ht => by
        symm; have hb' : bs_all[S0 + Pj + 1 + (9 * mk_j.seed.length + 1) + t]'(by omega) =
            (BitCodec.encode mk_j.seed ++ BitCodec.encode mk_j.counter)[(9 * mk_j.seed.length + 1) + t]'(by rw [List.length_append, hlen_seed, hlen_ctr]; omega) :=
          (getElem_idx_eq bs_all (by omega) (by omega)).trans (hmk_str _ (by omega))
        rw [hb', List.getElem_append_right (by rw [hlen_seed]; omega)]; simp [hlen_seed])
      hfL (fits_mono hfh (by dsimp only [h2] at hh2_end ⊢; simp only [Nat.reduceMul]; omega))
    obtain ⟨_, hML12⟩ := load2Hp0_det (spec := spec) (M := M) (oB + 176) dst 29 28 xD xE hbSnoc.left.left.left.left fp hp0 a m0 q0 bs_all (S0 + Pj1) hw (by omega) (by omega) hd_fp hfh0
    have hML3 := loadHp0Off_det (spec := spec) (M := M) (oB + 192) dst 27 xP (by simpa [mksSnocCode, Nat.add_assoc] using hbSnoc.left.left.left.right) fp hp0 a m0 q0 bs_all (S0 + Pj1) hw (by omega) hd_fp hfh0
    have hMCore := det_rd_alloc (spec := spec) (M := M)
      (P := fun c => c.data.regs regHp = h2 ∧ c.data.regs xD = h0 ∧ c.data.regs xF = h1 ∧ c.data.regs xE = c.data.mem (hp0 + 28) ∧
        c.data.regs xP = j ∧ h_in + 1 ≤ c.data.mem (hp0 + 28) ∧ c.data.mem (hp0 + 28) < h0)
      (Q := fun c c' => c'.data.regs regHp = h2 + 4 ∧ c'.data.regs xE = h2 + 3 ∧ c'.data.regs xP = j + 1 ∧
        c'.data.mem = Function.update (Function.update (Function.update (Function.update (Function.update c.data.mem h2 h0) (h2 + 1) h1) (h2 + 2) h2) (c.data.mem (hp0 + 28)) (h2 + 2)) (h2 + 3) 0)
      mksSnocCoreCode 13 (by simpa [mksSnocCode, Nat.add_assoc] using hbSnoc.left.left.right) w dst fp hp0 a (S0 + Pj1) m0 q0 bs_all
      (fun _ _ ⟨hH, _, _, _, hxP, _, _⟩ => by gsafe [mksSnocCoreCode, hH, hxP]; exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), fits_mono hfh (by omega), fits_mono hfh (by omega), fits_mono hfh (by omega), fits_mono hfh (by omega), fits_mono hfmks_len (by omega)⟩)
      (fun _ _ ⟨hH, _⟩ => by gsimp [mksSnocCoreCode, hH]; omega)
      (fun c _ ⟨hH, hxD, hxF, hxE, _, htl1, htl2⟩ x hx => by
        have hm : (execs mksSnocCoreCode c).data.mem = Function.update (Function.update (Function.update (Function.update (Function.update c.data.mem h2 h0) (h2 + 1) h1) (h2 + 2) h2) (c.data.mem (hp0 + 28)) (h2 + 2)) (h2 + 3) 0 := by
          gsimp [mksSnocCoreCode, hH, hxD, hxF, hxE]
        rw [hm]; upd_ne)
      (fun _ _ ⟨hH, hxD, hxF, hxE, hxP, _, _⟩ => ⟨by gsimp [mksSnocCoreCode, hH], by gsimp [mksSnocCoreCode, hH],
        by gsimp [mksSnocCoreCode, hxP], by gsimp [mksSnocCoreCode, hH, hxD, hxF, hxE]⟩)
    obtain ⟨_, hMS12⟩ := store2Hp0_det (spec := spec) (M := M) (oB + 213) dst 28 27 xE xP
      (blockAt_pair (by simpa [mksSnocCode, Nat.add_assoc] using hbSnoc.left.right) (by simpa [mksSnocCode, Nat.add_assoc] using hbSnoc.right))
      fp hp0 a m0 q0 bs_all (S0 + Pj1) hw (by omega) (by omega) hd_fp hfh0
    obtain ⟨_, hgChk⟩ := skipTagCheck_det (spec := spec) (M := M) (oB + 229) dst
      (by simpa only [List.length_append, List.length_cons, List.length_nil, readSeedKeyCode_length, storeHp0OffCode_length, readRawBlobCode_length, mksSnocCode_length, Nat.add_assoc] using hbody.right)
      fp hp0 a (S0 + Pj1) m0 q0 bs_all hw (htag (j + 1) (by omega)).1 hfL (fits_mono hfh0 (by omega))
    have hb12 : DetB (spec := spec) w M p oB 112 (MksReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 mks m0 m_in q0 bs_all (k + 1)) _
        (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj + 1 + (9 * mk_j.seed.length + 1)) c' ∧ c'.data.regs regHp = h1 ∧ c'.data.regs xF = h0 ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) h0 h1 c'.data.mem (.base .bv256) (bytesToKey32 mk_j.seed) h0 ∧ AgreeOn 0 h0 c.data.mem c'.data.mem) (1452 + 26 * mk_j.seed.length) :=
      (DetB.len_eq (len' := 112) (det_seq (det_pre hB1 fun _ h => h.2.1) hgSeed (fun _ _ hI ⟨hR1, _, hH1⟩ => ⟨hR1, hH1.trans hI.2.2.1⟩)) rfl).mono' (fun _ h => h)
        (fun _ _ _ ⟨⟨_, hm1, _⟩, ⟨hR2, hH2, hxF2, ⟨hm_hdr, _, hbd, hunp⟩, hag2⟩⟩ =>
          ⟨by simpa [Nat.add_assoc] using hR2, hH2, hxF2,
           ⟨by dsimp only [h0]; omega, by change Fits w (BitCodec.encode (bytesToKey32 mk_j.seed)).length; rw [encode_bv_length]; exact fits_two_pow_le hw (by norm_num),
            ⟨hm_hdr, le_rfl, by change h0 + 1 + wordsFor w (BitCodec.encode (bytesToKey32 mk_j.seed)).length ≤ h0 + 1 + wordsFor w 256; rw [← hH2]; exact hbd, hunp⟩⟩, hm1 ▸ hag2⟩) (by omega)
    have hb123 : DetB (spec := spec) w M p oB 120 _ _
        (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj + 1 + (9 * mk_j.seed.length + 1)) c' ∧ c'.data.regs regHp = h1 ∧ c'.data.mem (hp0 + 29) = h0 ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) h0 h1 c'.data.mem (.base .bv256) (bytesToKey32 mk_j.seed) h0 ∧ ∀ x, x < h0 → x ≠ hp0 + 29 → c'.data.mem x = c.data.mem x) (1460 + 26 * mk_j.seed.length) :=
      (DetB.len_eq (len' := 120) (det_seq hb12 hBS29 (fun _ _ _ h => h.1)) rfl).mono' (fun _ h => h)
        (fun _ _ _ ⟨⟨_, hH2, hxF2, hRsd, hag2⟩, ⟨hR3, hm3, hH3, _⟩⟩ =>
          ⟨hR3, hH3.trans hH2, by rw [hm3, Function.update_self, hxF2],
           Repr_stable w (@sEnc (atomicSig ℓ Pt) _) (fun x hx1 _ => by rw [hm3, Function.update_of_ne (by dsimp only [h0] at hx1; omega)]) _ _ _ hRsd,
           fun x hx h29 => by rw [hm3, Function.update_of_ne h29, hag2 x (Nat.zero_le _) hx]⟩) (by omega)
    have hb1234 : DetB (spec := spec) w M p oB 176 _ _
        (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj1) c' ∧ c'.data.regs regHp = h2 ∧ c'.data.regs xF = h1 ∧ c'.data.mem (hp0 + 29) = h0 ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) h0 h2 c'.data.mem (.base .bv256) (bytesToKey32 mk_j.seed) h0 ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) h0 h2 c'.data.mem (.base .u32) mk_j.counter h1 ∧ ∀ x, x < h0 → x ≠ hp0 + 29 → c'.data.mem x = c.data.mem x) (1643 + 26 * mk_j.seed.length) :=
      (DetB.len_eq (len' := 176) (det_seq hb123 hgCtr (fun _ _ _ ⟨hR3, hH3, _⟩ => ⟨hR3, hH3⟩)) rfl).mono' (fun _ h => h)
        (fun _ _ _ ⟨⟨_, _, hm29, hRsd, hk3⟩, ⟨hR4, hH4, hxF4, ⟨hm_hdr4, _, hbd4, hunp4⟩, hag4⟩⟩ =>
          have hH4' : h1 + 1 + wordsFor w (8 * 4) = h2 := rfl
          have hS_eq : S0 + Pj + 1 + (9 * mk_j.seed.length + 1) + 8 * 4 = S0 + Pj1 := by rw [hPj1_eq, hlen_mkj]; omega
          ⟨hS_eq ▸ hR4, hH4.trans hH4', hxF4, (hag4 (hp0 + 29) (Nat.zero_le _) (by dsimp only [h1, h0]; omega)).trans hm29,
           Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) (hag4.mono (Nat.zero_le _) le_rfl) (by dsimp only [h2, h1]; omega) _ _ _ hRsd,
           ⟨by dsimp only [h1, h0]; omega, by change Fits w (BitCodec.encode mk_j.counter).length; rw [hlen_ctr]; exact fits_two_pow_le hw (by norm_num),
            ⟨hm_hdr4, by dsimp only [h1]; omega, by change h1 + 1 + wordsFor w (BitCodec.encode mk_j.counter).length ≤ h2; rw [← hH4', ← hH4]; exact hbd4, hunp4⟩⟩,
           fun x hx h29 => (hag4 x (Nat.zero_le _) (by dsimp only [h1]; omega)).trans (hk3 x hx h29)⟩) (by omega)
    have hb5L := DetB.len_eq (len' := 200) (det_seq hb1234 (DetB.len_eq (len' := 24) (det_seq hML12 hML3 (fun _ _ _ h => h.1)) rfl) (fun _ _ _ h => h.1)) rfl
    have hb5C := DetB.len_eq (len' := 213) (det_seq hb5L hMCore
      (fun _ _ ⟨_, _, _, _, hm27_0, _, _, ⟨_, _, ts0, hm28_0, hInv0⟩, _⟩ ⟨⟨_, hH4, hxF4, hm29_4, _, _, hk4⟩, ⟨⟨_, hm5a, hH5a, hxD5, hxE5, hk5a⟩, ⟨hR5, hm5b, hH5b, hxP5, hk5b⟩⟩⟩ =>
        have htl := tailListInv_tail_lt hInv0
        have hm28_4 := (hk4 (hp0 + 28) (by dsimp only [h0]; omega) (by omega)).trans hm28_0
        ⟨hR5, hH5b.trans (hH5a.trans hH4), (hk5b xD (by decide) (by decide)).trans (hxD5.trans hm29_4),
         (hk5b xF (by decide) (by decide)).trans ((hk5a xF (by decide) (by decide) (by decide)).trans hxF4),
         by rw [hk5b xE (by decide) (by decide), hxE5, hm5b, hm5a],
         by rw [hxP5, hm5a, hk4 (hp0 + 27) (by dsimp only [h0]; omega) (by omega), hm27_0],
         by rw [hm5b, hm5a, hm28_4]; exact htl.1, by rw [hm5b, hm5a, hm28_4]; exact htl.2⟩)) rfl
    have hb5S := DetB.len_eq (len' := 229) (det_seq hb5C hMS12 (fun _ _ _ ⟨_, h⟩ => h.1)) rfl
    have hAllB := DetB.len_eq (len' := 251) (det_seq hb5S hgChk (fun _ _ _ ⟨_, h⟩ => h.1)) rfl
    refine ⟨_, hAllB.mono' (fun _ h => h)
      (fun c _ ⟨_, _, _, hm26_0, _, _, _, ⟨e_los0, cells0, ts0, hm28_0, hInv0⟩, hmod0⟩
        ⟨⟨⟨⟨⟨_, _, _, _, hRsd, hRctr, hk4⟩, ⟨⟨_, hm5a, _⟩, ⟨_, hm5b, _⟩⟩⟩, ⟨_, hHc, hxEc, hxPc, hmc⟩⟩, ⟨_, hms, hHs, _⟩⟩, ⟨hR8, hm8, hu3, hu4, hk8⟩⟩ => ?_)
      (by simp only [tBMK, hk, ↓reduceDIte, fMK, mk_j, j]; omega)⟩
    obtain ⟨htl1, htl2⟩ := tailListInv_tail_lt hInv0
    let m4 := (gCtr (execs (storeHp0OffCode dst xF 29) (gSeed (execs [.const u5 1, .bin .add xS xS u5] c)))).data.mem
    have hk4' : ∀ x, x < h0 → x ≠ hp0 + 29 → m4 x = c.data.mem x := hk4
    have hRsd' : Repr w (@sEnc (atomicSig ℓ Pt) _) h0 h2 m4 (.base .bv256) (bytesToKey32 mk_j.seed) h0 := hRsd
    have hRctr' : Repr w (@sEnc (atomicSig ℓ Pt) _) h0 h2 m4 (.base .u32) mk_j.counter h1 := hRctr
    have hm28_eq := (congrFun (hm5b.trans hm5a) (hp0 + 28)).trans ((hk4' (hp0 + 28) (by dsimp only [h0]; omega) (by omega)).trans hm28_0)
    have hm_tot := hm8.trans hms; rw [hmc, hm28_eq, hxEc, hxPc, hm5b, hm5a] at hm_tot
    change _ = Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update m4 h2 h0) (h2 + 1) h1) (h2 + 2) h2) ts0 (h2 + 2)) (h2 + 3) 0) (hp0 + 28) (h2 + 3)) (hp0 + 27) (j + 1) at hm_tot
    clear_value m4
    have h0_def : h0 = h_in + 2 + (mks.length - (k + 1)) * mksStride w := rfl
    rw [← h0_def] at hInv0 htl2
    have h0_ge : h_in + 2 ≤ h0 := by dsimp only [h0]; omega
    have h0_lt1 : h0 < h1 := by dsimp only [h1]; omega
    have h1_lt2 : h1 < h2 := by dsimp only [h2]; omega
    clear_value h2 h1 h0
    let m_pair := Function.update (Function.update m4 h2 h0) (h2 + 1) h1
    have hInv_mid := tailListInv_transfer hInv0 (m1 := m_pair) (fun x _ hx2 => by dsimp only [m_pair]; upd_ne; exact hk4' x hx2 (by omega)) le_rfl
    have hag_sd : AgreeOn h0 h2 m4 m_pair := fun x _ hx2 => by dsimp only [m_pair]; upd_ne
    have hR_pair : Repr w (@sEnc (atomicSig ℓ Pt) _) h0 (h2 + 2) m_pair (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt))) (evalMk mk_j) h2 :=
      ⟨by omega, by omega, le_rfl,
       by dsimp only [m_pair]; upd_ne; exact Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hag_sd (by omega) _ _ _ hRsd',
       by dsimp only [m_pair]; upd_ne; exact Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hag_sd (by omega) _ _ _ hRctr'⟩
    have hj_next : mks.length - k = j + 1 := by omega
    have htake_next : (mks.take (j + 1)).map evalMk = (mks.take j).map evalMk ++ [evalMk mk_j] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some, List.map_append, List.map_singleton]
    refine ⟨by omega, hj_next ▸ hR8, by rw [hk8 regHp (by decide), hHs, hHc, hj_next, ← hh2_end],
      by rw [hm_tot]; upd_ne; rw [hk4' (hp0 + 26) (by omega) (by omega), hm26_0], by rw [hm_tot, hj_next]; upd_ne,
      by rw [hu3, (htag (j + 1) (by omega)).2]; rcases Nat.eq_zero_or_pos k with rfl | hp
         · simp [show ¬ j + 1 < mks.length by omega]
         · simp [show k ≠ 0 by omega, show j + 1 < mks.length by omega], hu4,
      ⟨e_los0 ++ [h0], cells0 ++ [h2 + 2], h2 + 3, by rw [hm_tot]; upd_ne,
        by rw [hj_next, htake_next, ← hh2_end]
           exact tailListInv_snoc hInv_mid (by omega) hR_pair (by rw [hm_tot]; upd_ne) (by rw [hm_tot]; upd_ne)
             (fun x _ _ hne_ts => by rw [hm_tot]; repeat (first | rw [Function.update_of_ne hne_ts] | rw [Function.update_of_ne (by omega)]))⟩,
      fun x hx h26 h27 h28 h29 => by
        rw [hm_tot]; repeat (first | rw [Function.update_of_ne h27] | rw [Function.update_of_ne h28] | rw [Function.update_of_ne (by omega)])
        rw [hk4' x (by omega) h29, hmod0 x hx h26 h27 h28 h29]⟩
  obtain ⟨_, hgLoop⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.eq u3 u4)
    (MksReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 mks m0 m_in q0 bs_all) tBMK hbr hj
    (fun _ _ pc' hI => ⟨hI.1, readSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ _ ⟨_, _, _, _, _, hu3, hu4, _⟩ => by simp [condHolds, hu3, hu4])
    (fun _ _ _ ⟨_, _, _, _, _, hu3, hu4, _⟩ => by simp [condHolds, hu3, hu4]) hBody mks.length
  have hFS := stepXS1_det (spec := spec) (M := M) (o + 306) dst hbFin.left.left.left fp hp0 a
    (S0 + (mks.flatMap fun mk => true :: BitCodec.encode mk).length) m0 q0 bs_all hw (fits_mono hfL (by rw [henc, List.length_append, List.length_singleton] at hS_end; omega))
  obtain ⟨_, hFC⟩ := tailListFinishCore_det (spec := spec) (M := M) (o + 308) dst 26 27
    (blockAt_pair (blockAt_pair (by simpa [mksFinishCode] using hbFin.left.left.right) (by simpa [mksFinishCode, Nat.add_assoc] using hbFin.left.right))
      (by simpa [mksFinishCode, Nat.add_assoc] using hbFin.right))
    fp hp0 a (S0 + (BitCodec.encode mks).length) h_in mks.length m0 q0 bs_all hw (by omega) (by omega) hd_fp hfh0 hhp0_h
  have hgFin : DetB (spec := spec) w M p (o + 306) 19 (MksReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 mks m0 m_in q0 bs_all 0) _
      (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode mks).length) c' ∧
        c'.data.regs regHp = h_in + 2 + mks.length * mksStride w ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) h_in (c'.data.regs regHp) c'.data.mem (.list (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))) (mks.map evalMk) (c'.data.mem (hp0 + 26)) ∧
        ∀ x, x < h_in → x ≠ hp0 + 26 → x ≠ hp0 + 27 → x ≠ hp0 + 28 → x ≠ hp0 + 29 → c'.data.mem x = m_in x) 19 :=
    (DetB.len_eq (len' := 19) (det_seq (det_pre hFS fun _ h => by simpa [Nat.sub_zero, List.take_length] using h.2.1) hFC
      (fun _ _ ⟨_, _, _, hm26, hm27, _⟩ ⟨hR1, hm1, _⟩ => ⟨by simpa [henc, List.length_append, List.length_singleton, Nat.add_assoc] using hR1, (congrFun hm1 _).trans hm26, by rw [hm1, hm27]; simp⟩)) rfl).mono'
      (fun _ h => h) (fun _ _ ⟨_, _, hH0, hm26_0, _, _, _, ⟨_, _, _, _, hInv0⟩, hmod0⟩ ⟨⟨_, hm1, hH1⟩, ⟨hR_f, hH_f, hm_f⟩⟩ => by
        simp only [Nat.sub_zero, List.take_length] at hH0 hInv0
        have hH_tot := hH_f.trans (hH1.trans hH0)
        refine ⟨hR_f, hH_tot, ?_, fun x hx h26 h27 h28 h29 => by rw [hm_f, Function.update_of_ne (by omega), hm1]; exact hmod0 x hx h26 h27 h28 h29⟩
        rw [hm_f, Function.update_of_ne (by omega), hm1, hm26_0, hH_tot]
        exact tailListInv_finish hInv0 (by simpa using hfmks_len) (by rw [Function.update_self]; simp) (fun x hne => by rw [Function.update_of_ne hne])) le_rfl
  have hltv := loopTimeVar_list mks fMK (fun mk => 1800 + 26 * mk.seed.length) (fun _ => by simp only [fMK]; omega) mks.length le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hltv
  exact ⟨_, (det_chain_le (det_chain hgInit hgLoop (ltot := 306)) hgFin (ltot := 325)
    (ttot := 90 + (mks.map fun mk => 1800 + 26 * mk.seed.length).sum) (ht := by dsimp only [tBMK]; omega)).mono'
    (fun _ h => h) (fun _ _ ⟨_, hm0, hh0⟩ ⟨hR_f, hH_f, hRepr_f, hmod_f⟩ =>
      ⟨hR_f, by rw [hH_f, hh0]; omega, by rw [hH_f, hh0]; omega, hh0 ▸ hRepr_f,
       fun x hx h26 h27 h28 h29 => (hmod_f x (hh0 ▸ hx) h26 h27 h28 h29).trans (congrFun hm0.symm x)⟩) le_rfl⟩

/-! ### 8.3 `readRcsTake5Code`: `rcs.take 5` → `hp0 + 20` (`752` instrs) -/

@[expose] def rcWords (w : Nat) (rc : ReceiverChain) : Nat :=
  (1 + wordsFor w 256) + 23 + (2 + rc.messageKeys.length * mksStride w) + 6

private theorem rcWords_le {w : Nat} (hw : 16 ≤ w) (rc : ReceiverChain) :
    rcWords w rc ≤ 48 + 24 * rc.messageKeys.length := by
  have := wordsFor_256_le hw; have := Nat.mul_le_mul_left rc.messageKeys.length (mksStride_le hw); unfold rcWords; omega

@[expose] def rcCheckTailCode : List (RAMInstr numRegs) := [.const u5 5, .bin .sub u5 u5 xD, .bin .mul u3 u3 u5, .const u4 0]
@[expose] def rcCheckCode (dst : Nat) : List (RAMInstr numRegs) := skipTagCheckCode ++ loadHp0OffCode dst xD 22 ++ rcCheckTailCode
@[expose] def rcInitCode (dst : Nat) : List (RAMInstr numRegs) :=
  cEpsAllocHdrCode ++ storeHp0OffCode dst u3 20 ++ storeHp0OffCode dst xE 22 ++ storeHp0OffCode dst xD 23 ++ rcCheckCode dst

@[expose] def rcSnocCoreCode : List (RAMInstr numRegs) :=
  [.const u4 1, .copy u1 regHp, .store u1 xE, .bin .add u2 u1 u4, .store u2 xP,
   .bin .add u2 u2 u4, .store u2 xD, .bin .add u3 u2 u4, .store u3 u1, .bin .add u1 u3 u4, .store u1 u2,
   .store xF u1, .bin .add xF u1 u4, .const u3 0, .store xF u3, .bin .add regHp xF u4, .bin .add u5 u5 u4]

@[expose] def rcSnocCode (dst : Nat) : List (RAMInstr numRegs) :=
  loadHp0OffCode dst xD 24 ++ loadHp0OffCode dst xE 25 ++ loadHp0OffCode dst xP 26 ++
  loadHp0OffCode dst xF 23 ++ loadHp0OffCode dst u5 22 ++ rcSnocCoreCode ++
  storeHp0OffCode dst xF 23 ++ storeHp0OffCode dst u5 22

@[expose] def rcBodyCode (dst oB : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xS xS u5] ++ readRawToSpineCode 8 dst 24 (oB + 2) ++
  readCkOptCode dst (oB + 66) ++ readMksCode dst (oB + 236) ++ rcSnocCode dst ++ rcCheckCode dst

@[expose] def rcLoop (dst oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oL + 670) :: rcBodyCode dst (oL + 1) ++ [.jump oL]

@[expose] def rcFinishCode (dst : Nat) : List (RAMInstr numRegs) :=
  loadHp0OffCode dst xD 20 ++ loadHp0OffCode dst xE 22 ++ [.store xD xE]

@[expose] def readRcsTake5Code (dst o : Nat) : List (RAMInstr numRegs) :=
  rcInitCode dst ++ rcLoop dst (o + 65) ++ rcFinishCode dst

@[simp] theorem rcCheckTailCode_length : rcCheckTailCode.length = 4 := rfl
@[simp] theorem rcCheckCode_length (dst : Nat) : (rcCheckCode dst).length = 34 := by simp [rcCheckCode]
@[simp] theorem rcInitCode_length (dst : Nat) : (rcInitCode dst).length = 65 := by simp [rcInitCode]
@[simp] theorem rcSnocCoreCode_length : rcSnocCoreCode.length = 17 := rfl
@[simp] theorem rcSnocCode_length (dst : Nat) : (rcSnocCode dst).length = 73 := by simp [rcSnocCode]
@[simp] theorem rcBodyCode_length (dst oB : Nat) : (rcBodyCode dst oB).length = 668 := by simp [rcBodyCode]
@[simp] theorem rcLoop_length (dst oL : Nat) : (rcLoop dst oL).length = 670 := by simp [rcLoop]
@[simp] theorem rcFinishCode_length (dst : Nat) : (rcFinishCode dst).length = 17 := by simp [rcFinishCode]
@[simp] theorem readRcsTake5Code_length (dst o : Nat) : (readRcsTake5Code dst o).length = 752 := by simp [readRcsTake5Code]

set_option linter.unusedSimpArgs false in
private theorem rcCheck_det (o dst : Nat) (hb : BlockAt p o (rcCheckCode dst))
    (fp hp0 a S cnt : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (hw : 16 ≤ w) (hS_lt : S < bs_all.length) (hfL : Fits w bs_all.length) (hd_fp : Fits w (fp + dst)) (hfh0 : Fits w (hp0 + 30)) :
    ∃ g, DetB (spec := spec) w M p o 34
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S c ∧ c.data.mem (hp0 + 22) = cnt) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs u3 = (if bs_all[S]'hS_lt then 1 else 0) * (5 - cnt) ∧ c'.data.regs u4 = 0) 34 := by
  obtain ⟨_, hgSk⟩ := skipTagCheck_det (spec := spec) (M := M) o dst hb.left.left fp hp0 a S m0 q0 bs_all hw hS_lt hfL (fits_mono hfh0 (by omega))
  have hLd := loadHp0Off_det (spec := spec) (M := M) (o + 22) dst 22 xD (by simpa only [skipTagCheckCode_length] using hb.left.right) fp hp0 a m0 q0 bs_all S hw (by omega) hd_fp hfh0
  have hTl := det_rd_noS (spec := spec) (M := M)
    (P := fun c => c.data.regs u3 = (if bs_all[S]'hS_lt then 1 else 0) ∧ c.data.regs xD = cnt)
    (Q := fun _ c' => c'.data.regs u3 = (if bs_all[S]'hS_lt then 1 else 0) * (5 - cnt) ∧ c'.data.regs u4 = 0)
    rcCheckTailCode 4 (by simpa only [List.length_append, skipTagCheckCode_length, loadHp0OffCode_length, Nat.add_assoc] using hb.right)
    w dst fp hp0 a S S m0 q0 bs_all
    (fun _ _ ⟨hu3, hxD⟩ => by
      have hb01 : (if bs_all[S]'hS_lt then 1 else 0) ≤ 1 := by split <;> omega
      have hmul : (if bs_all[S]'hS_lt then 1 else 0) * (5 - cnt) ≤ 5 := le_trans (Nat.mul_le_mul hb01 (Nat.sub_le 5 cnt)) (by omega)
      gsafe [rcCheckTailCode, hu3, hxD]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_mono (fits_two_pow_le hw (by norm_num : 5 < 2 ^ 16)) (Nat.sub_le 5 cnt),
        fits_mono (fits_two_pow_le hw (by norm_num : 5 < 2 ^ 16)) hmul, fits_two_pow_le hw (by norm_num)⟩)
    (fun _ hR _ => by gsimp [rcCheckTailCode, hR.s])
    (fun _ _ ⟨hu3, hxD⟩ => ⟨by gsimp [rcCheckTailCode, hu3, hxD], by gsimp [rcCheckTailCode]⟩)
  have h1 := hgSk.mono' (Pre' := fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S c ∧ c.data.mem (hp0 + 22) = cnt)
    (Q' := fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs u3 = (if bs_all[S]'hS_lt then 1 else 0) ∧ c'.data.mem (hp0 + 22) = cnt)
    (fun _ h => h.1) (fun _ _ ⟨_, hmc⟩ ⟨hR, hm, hu3, _, hk⟩ => ⟨hR, hm, hk regHp (by decide), hu3, by rw [hm, hmc]⟩) le_rfl
  have h12 := DetB.len_eq (len' := 30) (det_seq h1 hLd (fun _ _ _ h => h.1)) rfl
  exact ⟨_, (DetB.len_eq (len' := 34) (det_seq h12 hTl
    (fun _ _ _ ⟨⟨_, _, _, hu3, hmc⟩, ⟨hR, _, _, hxD, hk⟩⟩ => ⟨hR, (hk u3 (by decide) (by decide)).trans hu3, hxD.trans hmc⟩)) rfl).mono'
    (fun _ h => h) (fun _ _ _ ⟨⟨⟨_, hm1, hH1, _, _⟩, ⟨_, hm2, hH2, _, _⟩⟩, ⟨hR3, hm3, hH3, hu3, hu4⟩⟩ =>
      ⟨hR3, hm3.trans (hm2.trans hm1), hH3.trans (hH2.trans hH1), hu3, hu4⟩) le_rfl⟩

@[expose] def RcReadInv {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (w dst fp hp0 a h_in S0 : Nat) (rcs5 : List ReceiverChain) (m0 m_in : Nat → Nat)
    (q0 : Nat) (bs_all : List Bool) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let j := rcs5.length - k
  k ≤ rcs5.length ∧ ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + ((rcs5.take j).flatMap fun rc => true :: BitCodec.encode rc).length) c ∧
  c.data.mem (hp0 + 20) = h_in ∧ c.data.mem (hp0 + 22) = j ∧
  (k = 0 → c.data.regs u3 = 0) ∧ (0 < k → 0 < c.data.regs u3) ∧ c.data.regs u4 = 0 ∧
  (∃ hp_cur e_los cells tail_slot, c.data.regs regHp = hp_cur ∧ hp_cur ≤ h_in + 2 + ((rcs5.take j).map (rcWords w)).sum ∧
    c.data.mem (hp0 + 23) = tail_slot ∧
    TailListInv w (@sEnc (atomicSig ℓ Pt) _) (drRecvChainT (ℓ := ℓ) (Pt := Pt)) (hp0 + 30) h_in ((rcs5.take j).map evalRecvChain) e_los cells tail_slot hp_cur c.data.mem) ∧
  StageMod hp0 20 h_in m_in c.data.mem

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem readRcsTake5_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o dst hp_lim : Nat) (hb : BlockAt p o (readRcsTake5Code dst o))
    (fp hp0 a S0 : Nat) (rcs : List ReceiverChain) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (hw : 16 ≤ w)
    (hfmks : ∀ rc ∈ rcs.take 5, Fits w rc.messageKeys.length)
    (hS_end : S0 + (BitCodec.encode rcs).length ≤ bs_all.length)
    (hrcs_eq : ∀ t (ht : t < (BitCodec.encode rcs).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode rcs)[t]'ht)
    (hfL : Fits w bs_all.length) (hfh : Fits w (hp_lim + 2 + ((rcs.take 5).map (rcWords w)).sum + 30)) :
    ∃ g, DetB (spec := spec) w M p o 752
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + ((rcs.take 5).flatMap fun rc => true :: BitCodec.encode rc).length) c' ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + (2 + ((rcs.take 5).map (rcWords w)).sum) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) (c'.data.regs regHp) c'.data.mem (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))) ((rcs.take 5).map evalRecvChain) (c'.data.mem (hp0 + 20)) ∧
        StageMod hp0 20 (c.data.regs regHp) c.data.mem c'.data.mem)
      (100 + ((rcs.take 5).map fun rc => 3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum).sum) := by
  set rcs5 := rcs.take 5; have hrcs5_le : rcs5.length ≤ 5 := List.length_take_le 5 rcs
  set tail_bs := ((rcs.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++ [false]
  have henc : BitCodec.encode rcs = (rcs5.flatMap fun rc => true :: BitCodec.encode rc) ++ tail_bs := by
    rw [encodeList_eq_flatMap rcs]; conv_lhs => rw [← List.take_append_drop 5 rcs, List.flatMap_append]
    simp only [rcs5, tail_bs, List.append_assoc]
  have htail_pos : 1 ≤ tail_bs.length := by simp only [tail_bs, List.length_append, List.length_singleton]; omega
  have hS_end' : S0 + ((rcs5.flatMap fun rc => true :: BitCodec.encode rc) ++ tail_bs).length ≤ bs_all.length := by rwa [← henc]
  have hrcs_eq' : ∀ t (ht : t < ((rcs5.flatMap fun rc => true :: BitCodec.encode rc) ++ tail_bs).length),
      bs_all[S0 + t]'(by omega) = ((rcs5.flatMap fun rc => true :: BitCodec.encode rc) ++ tail_bs)[t]'ht :=
    fun t ht => (hrcs_eq t (by rwa [henc])).trans (by congr 1)
  have hbInit := hb.left.left
  have hbFin : BlockAt p (o + 735) (rcFinishCode dst) := by simpa only [List.length_append, rcInitCode_length, rcLoop_length, Nat.add_assoc] using hb.right
  refine det_param_readSt_lim (fun m_in h_in hh_lim hfp_a ha_hp0 hhp0_h => ?_)
  have hd_fp : Fits w (fp + dst) := fits_mono hfh (by omega)
  have hfh0 : Fits w (hp0 + 30) := fits_mono hfh (by omega)
  have hrc_chk : ∀ j (hj : j ≤ rcs5.length),
      let Pj := ((rcs5.take j).flatMap fun rc => true :: BitCodec.encode rc).length
      ∃ hlt : S0 + Pj < bs_all.length,
        ((j = rcs5.length → (if bs_all[S0 + Pj]'hlt then 1 else 0) * (5 - j) = 0) ∧
         (j < rcs5.length → 0 < (if bs_all[S0 + Pj]'hlt then 1 else 0) * (5 - j))) := by
    intro j hj Pj
    have hPj_le := take_flatMap_length_le (fun rc => true :: BitCodec.encode rc) rcs5 j
    have hlt : S0 + Pj < bs_all.length := by rw [List.length_append] at hS_end'; omega
    refine ⟨hlt, fun hjeq => ?_, fun hjlt => ?_⟩
    · subst hjeq; rcases (show rcs.length ≤ 5 ∨ 5 < rcs.length by omega) with hle5 | hgt5
      · have htail_eq : tail_bs = [false] := by simp [tail_bs, List.drop_eq_nil_of_le hle5]
        have hbit : bs_all[S0 + Pj]'hlt = false := by
          rw [hrcs_eq' Pj (by rw [List.length_append]; omega)]
          have hg : ((rcs5.flatMap fun rc => true :: BitCodec.encode rc) ++ tail_bs)[Pj]'(by rw [List.length_append]; omega) =
              ((rcs5.flatMap fun rc => true :: BitCodec.encode rc) ++ [false])[Pj]'(by rw [List.length_append, List.length_singleton]; omega) := by congr 1; exact congrArg (List.append _) htail_eq
          rw [hg]; dsimp only [Pj]; simp only [List.take_length]; exact (flatMap_tag_end BitCodec.encode rcs5 false []).2
        simp [hbit]
      · simp [show rcs5.length = 5 by simp [rcs5]; omega]
    · have hbit : bs_all[S0 + Pj]'hlt = true := (hrcs_eq' Pj (by rw [List.length_append]; omega)).trans (flatMap_tag_lt BitCodec.encode rcs5 tail_bs hjlt).2
      rw [hbit]; simp; omega
  obtain ⟨_, hIB⟩ := tailListInitBase_det (spec := spec) (M := M) o dst 20 22 23 hbInit.left fp hp0 a S0 h_in m0 m_in q0 bs_all hw (by omega) (by omega) (by omega) hd_fp hfh0 (fits_mono hfh (by omega)) hhp0_h
  have hS0_lt : S0 < bs_all.length := by simpa using (hrc_chk 0 (Nat.zero_le _)).1
  obtain ⟨_, hgChk0⟩ := rcCheck_det (spec := spec) (M := M) (o + 31) dst
    (by simpa only [List.length_append, cEpsAllocHdrCode_length, storeHp0OffCode_length, Nat.add_assoc] using hbInit.right)
    fp hp0 a S0 0 m0 q0 bs_all hw hS0_lt hfL hd_fp hfh0
  have hgInit : DetB (spec := spec) w M p o 65
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.mem = m_in ∧ c.data.regs regHp = h_in) _
      (fun _ c' => RcReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 rcs5 m0 m_in q0 bs_all rcs5.length c') 65 :=
    (DetB.len_eq (len' := 65) (det_seq hIB hgChk0 (fun _ _ _ ⟨hR, _, hm⟩ => ⟨hR, by rw [hm]; upd_ne⟩)) rfl).mono' (fun _ h => h)
      (fun _ _ _ ⟨⟨_, hH0, hm0_i⟩, ⟨hR4, hm4, hH4, hu3, hu4⟩⟩ =>
        have hm := hm4.trans hm0_i; have hchk0 := (hrc_chk 0 (Nat.zero_le _)).2
        have hbit_eq := getElem_idx_eq bs_all (show S0 = S0 + 0 by simp) hS0_lt
        ⟨le_rfl, by simpa [Nat.sub_self] using hR4, by rw [hm]; upd_ne, by rw [hm, Nat.sub_self]; upd_ne,
         fun hz => by rw [hu3, hbit_eq]; exact hchk0.1 hz.symm, fun hp => by rw [hu3, hbit_eq]; exact hchk0.2 hp, hu4,
         ⟨h_in + 2, [], [], h_in + 1, hH4.trans hH0, by simp [Nat.sub_self], by rw [hm]; upd_ne,
          by simpa [Nat.sub_self] using tailListInv_init w (@sEnc (atomicSig ℓ Pt) _) _ _ (by omega) (by omega)⟩,
         fun x hx h20 hsp => by rw [hm]; rcases hsp with hlt22 | hge30 <;> upd_ne⟩) le_rfl
  let oL := o + 65; let oB := oL + 1
  obtain ⟨hbr, hj, hbody⟩ := blockAt_while_parts (lb := 668) (by simpa only [rcInitCode_length, rcLoop, Nat.add_assoc] using hb.left.right) (rcBodyCode_length _ _)
  have hbSnoc : BlockAt p (oB + 561) (rcSnocCode dst) := by
    simpa only [List.length_append, List.length_cons, List.length_nil, readRawToSpineCode_length, readCkOptCode_length, readMksCode_length, Nat.add_assoc] using hbody.left.right
  let fRC : ReceiverChain → Nat := fun rc => 3171 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum
  let tBRC : Nat → Nat := fun k => if h : k + 1 ≤ rcs5.length then fRC (rcs5[rcs5.length - (k + 1)]'(by omega)) else 0
  have hBody : ∀ k, ∃ gB, DetB (spec := spec) w M p oB 668
      (RcReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 rcs5 m0 m_in q0 bs_all (k + 1)) gB
      (fun _ c' => RcReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 rcs5 m0 m_in q0 bs_all k c') (tBRC k) := by
    intro k; by_cases hk : k + 1 ≤ rcs5.length
    swap; · exact det_vac_of fun _ hc => hk hc.1
    set j := rcs5.length - (k + 1)
    have hj_lt : j < rcs5.length := by omega
    set rc_j := rcs5[j]'hj_lt
    have hlen_srk := encode_publicKey_len rc_j.senderRatchetKey
    let lCk := (BitCodec.encode rc_j.chainKey).length; let lMks := (BitCodec.encode rc_j.messageKeys).length
    have hlen_rcj : (BitCodec.encode rc_j).length = 256 + lCk + lMks := by
      change (BitCodec.encode rc_j.senderRatchetKey ++ (BitCodec.encode rc_j.chainKey ++ BitCodec.encode rc_j.messageKeys)).length = _
      rw [List.length_append, List.length_append, hlen_srk]; dsimp only [lCk, lMks]; omega
    let Pj := ((rcs5.take j).flatMap fun rc => true :: BitCodec.encode rc).length
    let Pj1 := ((rcs5.take (j + 1)).flatMap fun rc => true :: BitCodec.encode rc).length
    have hPj1_eq : Pj1 = Pj + 1 + (BitCodec.encode rc_j).length := by simp only [Pj1, Pj, rc_j, take_succ_flatMap _ rcs5 j hj_lt, List.length_append, List.length_cons]; omega
    have hPj1_le := take_flatMap_length_le (fun rc => true :: BitCodec.encode rc) rcs5 (j + 1)
    have hS_end_v : S0 + (rcs5.flatMap fun rc => true :: BitCodec.encode rc).length + tail_bs.length ≤ bs_all.length := by rw [List.length_append] at hS_end'; omega
    have hrc_str : ∀ t (ht : t < (BitCodec.encode rc_j).length), bs_all[S0 + Pj + 1 + t]'(by omega) = (BitCodec.encode rc_j)[t]'ht :=
      fun t ht => (streamList_elem_bit BitCodec.encode rcs5 tail_bs hS_end' hrcs_eq' hj_lt ht).2
    have hsum_step : ((rcs5.take (j + 1)).map (rcWords w)).sum = ((rcs5.take j).map (rcWords w)).sum + rcWords w rc_j := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hsum_le : ((rcs5.take (j + 1)).map (rcWords w)).sum ≤ (rcs5.map (rcWords w)).sum := by
      (conv_rhs => rw [← List.take_append_drop (j + 1) rcs5, List.map_append, List.sum_append]); omega
    refine det_param _ (fun c => c.data.regs regHp)
      (fun hp_cur c => RcReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 rcs5 m0 m_in q0 bs_all (k + 1) c ∧ c.data.regs regHp = hp_cur) _
      (fun c hc => ⟨hc, rfl⟩) (fun hp_cur => ?_)
    by_cases hcur : hp_cur ≤ h_in + 2 + ((rcs5.take j).map (rcWords w)).sum ∧ h_in + 2 ≤ hp_cur
    swap; · exact det_vac_of fun _ ⟨⟨_, _, _, _, _, _, _, ⟨_, _, _, _, hhc, hle, _, hInv⟩, _⟩, hh⟩ => hcur ⟨by rw [← hh, hhc]; exact hle, by rw [← hh, hhc]; exact hInv.hhdr⟩
    obtain ⟨hcur_le, hcur_ge⟩ := hcur
    let lim1 := hp_cur + (1 + wordsFor w 256); let lim2 := lim1 + 23; let lim3 := lim2 + (2 + rc_j.messageKeys.length * mksStride w)
    have hlim3_eq : lim3 + 6 = hp_cur + rcWords w rc_j := by simp only [lim3, lim2, lim1, rcWords]; omega
    have hB1 := stepXS1_det (spec := spec) (M := M) oB dst hbody.left.left.left.left.left fp hp0 a (S0 + Pj) m0 q0 bs_all hw (fits_mono hfL (by omega))
    obtain ⟨gSrk, hgSrk⟩ := readRawToSlot_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt)
      (oB + 2) 8 dst 24 32 hp_cur .pk rc_j.senderRatchetKey hbody.left.left.left.left.right fp hp0 a (S0 + Pj + 1) m0 q0 bs_all (BitCodec.encode rc_j.senderRatchetKey) hw
      (by omega) le_rfl (by decide) (by omega) rfl hlen_srk (by omega)
      (fun t ht => by
        symm; have hb' : bs_all[S0 + Pj + 1 + t]'(by omega) = (BitCodec.encode rc_j.senderRatchetKey ++ (BitCodec.encode rc_j.chainKey ++ BitCodec.encode rc_j.messageKeys))[t]'(by rw [List.length_append, List.length_append, hlen_srk]; omega) := hrc_str t (by omega)
        exact hb'.trans (List.getElem_append_left (by rw [hlen_srk]; exact ht)))
      hfL (fits_mono hfh (by dsimp only [lim3, lim2, lim1] at hlim3_eq ⊢; simp only [Nat.reduceMul]; omega))
    obtain ⟨gCk, hgCk⟩ := readCkOpt_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt)
      (oB + 66) dst lim1 (by simpa only [List.length_append, List.length_cons, List.length_nil, readRawToSpineCode_length, Nat.add_assoc] using hbody.left.left.left.right)
      fp hp0 a (S0 + Pj + 257) rc_j.chainKey m0 q0 bs_all hw (by omega)
      (fun t ht => by
        have hb' : bs_all[S0 + Pj + 257 + t]'(by omega) = (BitCodec.encode rc_j.senderRatchetKey ++ (BitCodec.encode rc_j.chainKey ++ BitCodec.encode rc_j.messageKeys))[256 + t]'(by rw [List.length_append, List.length_append, hlen_srk]; omega) :=
          (getElem_idx_eq bs_all (by omega) (by omega)).trans (hrc_str (256 + t) (by omega))
        rw [hb', List.getElem_append_right (by rw [hlen_srk]; omega)]; simp only [hlen_srk, show 256 + t - 256 = t by omega]; exact List.getElem_append_left ht)
      hfL (fits_mono hfh (by dsimp only [lim3, lim2] at hlim3_eq ⊢; omega))
    obtain ⟨gMks, hgMks⟩ := readMks_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt)
      (oB + 236) dst lim2 (by simpa only [List.length_append, List.length_cons, List.length_nil, readRawToSpineCode_length, readCkOptCode_length, Nat.add_assoc] using hbody.left.left.right)
      fp hp0 a (S0 + Pj + 257 + lCk) rc_j.messageKeys m0 q0 bs_all hw (hfmks rc_j (List.getElem_mem hj_lt)) (by omega)
      (fun t ht => by
        have hb' : bs_all[S0 + Pj + 257 + lCk + t]'(by omega) = (BitCodec.encode rc_j.senderRatchetKey ++ (BitCodec.encode rc_j.chainKey ++ BitCodec.encode rc_j.messageKeys))[256 + lCk + t]'(by rw [List.length_append, List.length_append, hlen_srk]; dsimp only [lCk, lMks]; omega) :=
          (getElem_idx_eq bs_all (by omega) (by omega)).trans (hrc_str (256 + lCk + t) (by omega))
        rw [hb', List.getElem_append_right (by rw [hlen_srk]; omega)]; simp only [hlen_srk, show 256 + lCk + t - 256 = lCk + t by omega]
        rw [List.getElem_append_right (by dsimp only [lCk]; omega)]; dsimp only [lCk]; simp [Nat.add_sub_cancel_left])
      hfL (fits_mono hfh (by dsimp only [lim3] at hlim3_eq ⊢; omega))
    obtain ⟨_, hRL12⟩ := load2Hp0_det (spec := spec) (M := M) (oB + 561) dst 24 25 xD xE hbSnoc.left.left.left.left.left.left fp hp0 a m0 q0 bs_all (S0 + Pj1) hw (by omega) (by omega) hd_fp hfh0
    obtain ⟨_, hRL34⟩ := load2Hp0_det (spec := spec) (M := M) (oB + 577) dst 26 23 xP xF
      (blockAt_pair (by simpa [rcSnocCode, Nat.add_assoc] using hbSnoc.left.left.left.left.left.right) (by simpa [rcSnocCode, Nat.add_assoc] using hbSnoc.left.left.left.left.right))
      fp hp0 a m0 q0 bs_all (S0 + Pj1) hw (by omega) (by omega) hd_fp hfh0
    have hRL5 := loadHp0Off_det (spec := spec) (M := M) (oB + 593) dst 22 u5 (by simpa [rcSnocCode, Nat.add_assoc] using hbSnoc.left.left.left.right) fp hp0 a m0 q0 bs_all (S0 + Pj1) hw (by omega) hd_fp hfh0
    have hRLAll : DetB (spec := spec) w M p (oB + 561) 40 (ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj1)) _
        (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj1) c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧
          c'.data.regs xD = c.data.mem (hp0 + 24) ∧ c'.data.regs xE = c.data.mem (hp0 + 25) ∧ c'.data.regs xP = c.data.mem (hp0 + 26) ∧
          c'.data.regs xF = c.data.mem (hp0 + 23) ∧ c'.data.regs u5 = c.data.mem (hp0 + 22)) 40 :=
      (DetB.len_eq (len' := 40) (det_seq (DetB.len_eq (len' := 32) (det_seq hRL12 hRL34 (fun _ _ _ h => h.1)) rfl) hRL5 (fun _ _ _ ⟨_, h⟩ => h.1)) rfl).mono'
        (fun _ h => h) (fun _ _ _ ⟨⟨⟨_, hm1, hh1, hD1, hE1, _⟩, ⟨_, hm2, hh2, hP2, hF2, hk2⟩⟩, ⟨hR3, hm3, hh3, hu5, hk3⟩⟩ =>
          ⟨hR3, hm3.trans (hm2.trans hm1), hh3.trans (hh2.trans hh1), (hk3 xD (by decide) (by decide)).trans ((hk2 xD (by decide) (by decide) (by decide)).trans hD1),
           (hk3 xE (by decide) (by decide)).trans ((hk2 xE (by decide) (by decide) (by decide)).trans hE1),
           (hk3 xP (by decide) (by decide)).trans (hP2.trans (congrFun hm1 _)),
           (hk3 xF (by decide) (by decide)).trans (hF2.trans (congrFun hm1 _)), hu5.trans (congrFun (hm2.trans hm1) _)⟩) le_rfl
    have hRCore := det_rd_alloc (spec := spec) (M := M)
      (P := fun c => c.data.regs regHp ≤ lim3 ∧ hp_cur ≤ c.data.regs regHp ∧
        c.data.regs xD = c.data.mem (hp0 + 24) ∧ c.data.regs xE = c.data.mem (hp0 + 25) ∧ c.data.regs xP = c.data.mem (hp0 + 26) ∧
        c.data.regs xF = c.data.mem (hp0 + 23) ∧ c.data.regs u5 = j ∧ h_in + 1 ≤ c.data.mem (hp0 + 23) ∧ c.data.mem (hp0 + 23) < hp_cur)
      (Q := fun c c' => let h3 := c.data.regs regHp
        c'.data.regs regHp = h3 + 6 ∧ c'.data.regs xF = h3 + 5 ∧ c'.data.regs u5 = j + 1 ∧
        c'.data.mem = Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update c.data.mem
          h3 (c.data.mem (hp0 + 25))) (h3 + 1) (c.data.mem (hp0 + 26))) (h3 + 2) (c.data.mem (hp0 + 24))) (h3 + 3) h3) (h3 + 4) (h3 + 2)) (c.data.mem (hp0 + 23)) (h3 + 4)) (h3 + 5) 0)
      rcSnocCoreCode 17 (by simpa [rcSnocCode, Nat.add_assoc] using hbSnoc.left.left.right) w dst fp hp0 a (S0 + Pj1) m0 q0 bs_all
      (fun _ _ ⟨hH_le, _, _, _, _, _, hu5, _, _⟩ => by
        gsafe [rcSnocCoreCode, hu5]
        exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfh (by omega), fits_mono hfh (by omega), fits_mono hfh (by omega), fits_mono hfh (by omega),
          fits_mono hfh (by omega), fits_two_pow_le hw (by norm_num), fits_mono hfh (by omega), fits_two_pow_le hw (by omega)⟩)
      (fun _ _ _ => by gsimp [rcSnocCoreCode]; omega)
      (fun c _ ⟨_, hH_ge, hxD, hxE, hxP, hxF, _, hts_ge, hts_lt⟩ x hx => by
        have hm : (execs rcSnocCoreCode c).data.mem = Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update c.data.mem
            (c.data.regs regHp) (c.data.mem (hp0 + 25))) (c.data.regs regHp + 1) (c.data.mem (hp0 + 26))) (c.data.regs regHp + 2) (c.data.mem (hp0 + 24)))
            (c.data.regs regHp + 3) (c.data.regs regHp)) (c.data.regs regHp + 4) (c.data.regs regHp + 2)) (c.data.mem (hp0 + 23)) (c.data.regs regHp + 4)) (c.data.regs regHp + 5) 0 := by
          gsimp [rcSnocCoreCode, hxD, hxE, hxP, hxF]
        rw [hm]; upd_ne)
      (fun _ _ ⟨_, _, hxD, hxE, hxP, hxF, hu5, _, _⟩ => ⟨by gsimp [rcSnocCoreCode], by gsimp [rcSnocCoreCode], by gsimp [rcSnocCoreCode, hu5], by gsimp [rcSnocCoreCode, hxD, hxE, hxP, hxF]⟩)
    obtain ⟨_, hRS12⟩ := store2Hp0_det (spec := spec) (M := M) (oB + 618) dst 23 22 xF u5
      (blockAt_pair (by simpa [rcSnocCode, Nat.add_assoc] using hbSnoc.left.right) (by simpa [rcSnocCode, Nat.add_assoc] using hbSnoc.right))
      fp hp0 a m0 q0 bs_all (S0 + Pj1) hw (by omega) (by omega) hd_fp hfh0
    obtain ⟨_, hgChk⟩ := rcCheck_det (spec := spec) (M := M) (oB + 634) dst
      (by simpa only [List.length_append, List.length_cons, List.length_nil, readRawToSpineCode_length, readCkOptCode_length, readMksCode_length, rcSnocCode_length, Nat.add_assoc] using hbody.right)
      fp hp0 a (S0 + Pj1) (j + 1) m0 q0 bs_all hw (hrc_chk (j + 1) (by omega)).1 hfL hd_fp hfh0
    have hb12 : DetB (spec := spec) w M p oB 66
        (fun c => RcReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 rcs5 m0 m_in q0 bs_all (k + 1) c ∧ c.data.regs regHp = hp_cur) _
        (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj + 257) c' ∧ hp_cur ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ lim1 ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) hp_cur (c'.data.regs regHp) c'.data.mem (.base .pk) rc_j.senderRatchetKey (c'.data.mem (hp0 + 24)) ∧
          ∀ x, x < hp_cur → x ≠ hp0 + 24 → c'.data.mem x = c.data.mem x) 1369 :=
      (DetB.len_eq (len' := 66) (det_seq (det_pre hB1 fun _ h => h.1.2.1) hgSrk (fun _ _ ⟨_, hh0⟩ ⟨hR1, _, hH1⟩ => ⟨hR1, le_of_eq (hH1.trans hh0)⟩)) rfl).mono' (fun _ h => h)
        (fun _ _ ⟨_, hh0⟩ ⟨⟨_, hm1, hH1⟩, ⟨hR2, hH2, hm24, hRsrk, hk2⟩⟩ =>
          have h1 : _ = hp_cur := hH1.trans hh0
          ⟨by simpa [show S0 + Pj + 1 + 8 * 32 = S0 + Pj + 257 by omega] using hR2, by rw [hH2, h1]; omega,
           by rw [hH2, h1]; dsimp only [lim1]; simp only [Nat.reduceMul]; omega,
           by rw [hm24, h1]; rwa [h1] at hRsrk, fun x hx h24 => (hk2 x (h1.symm ▸ hx) h24).trans (congrFun hm1 x)⟩) (by decide)
    have hb123 : DetB (spec := spec) w M p oB 236 _ _
        (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj + 257 + lCk) c' ∧ hp_cur ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ lim2 ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) hp_cur (c'.data.regs regHp) c'.data.mem (.base .pk) rc_j.senderRatchetKey (c'.data.mem (hp0 + 24)) ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) hp_cur (c'.data.regs regHp) c'.data.mem (.opt (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))) (rc_j.chainKey.map evalChainKey) (c'.data.mem (hp0 + 25)) ∧
          ∀ x, x < hp_cur → x ≠ hp0 + 24 → x ≠ hp0 + 25 → x ≠ hp0 + 29 → c'.data.mem x = c.data.mem x) 2974 :=
      (DetB.len_eq (len' := 236) (det_seq hb12 hgCk (fun _ _ _ ⟨hR2, _, hle2, _⟩ => ⟨hR2, hle2⟩)) rfl).mono' (fun _ h => h)
        (fun _ _ _ ⟨⟨_, hge1, hle1, hRsrk, hk2⟩, ⟨hR3, hge2, hle2, hRck, hk3⟩⟩ =>
          ⟨hR3, by omega, by dsimp only [lim2]; omega,
           by rw [hk3 (hp0 + 24) (by omega) (by omega) (by omega)]; exact Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) (fun x _ hx2 => hk3 x hx2 (by omega) (by omega)) hge2 _ _ _ hRsrk,
           Repr_mono_hb (S := atomicSig ℓ Pt) hge1 _ _ _ hRck,
           fun x hx h24 h25 h29 => (hk3 x (by omega) h25 h29).trans (hk2 x hx h24)⟩) (by decide)
    have hb1234 : DetB (spec := spec) w M p oB 561 _ _
        (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj1) c' ∧ hp_cur ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ lim3 ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) hp_cur (c'.data.regs regHp) c'.data.mem (.base .pk) rc_j.senderRatchetKey (c'.data.mem (hp0 + 24)) ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) hp_cur (c'.data.regs regHp) c'.data.mem (.opt (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))) (rc_j.chainKey.map evalChainKey) (c'.data.mem (hp0 + 25)) ∧
          Repr w (@sEnc (atomicSig ℓ Pt) _) hp_cur (c'.data.regs regHp) c'.data.mem (.list (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))) (rc_j.messageKeys.map evalMk) (c'.data.mem (hp0 + 26)) ∧
          ∀ x, x < hp_cur → x ≠ hp0 + 24 → x ≠ hp0 + 25 → x ≠ hp0 + 26 → x ≠ hp0 + 27 → x ≠ hp0 + 28 → x ≠ hp0 + 29 → c'.data.mem x = c.data.mem x)
        (3064 + (rc_j.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum) :=
      (DetB.len_eq (len' := 561) (det_seq hb123 hgMks (fun _ _ _ ⟨hR3, _, hle3, _⟩ => ⟨hR3, hle3⟩)) rfl).mono' (fun _ h => h)
        (fun _ _ _ ⟨⟨_, hge2, hle2, hRsrk, hRck, hk3⟩, ⟨hR4, hge3, hle3, hRmks, hk4⟩⟩ =>
          have hag34 : AgreeOn hp_cur _ _ _ := fun x _ hx2 => hk4 x hx2 (by omega) (by omega) (by omega) (by omega)
          have hS_eq : S0 + Pj + 257 + lCk + lMks = S0 + Pj1 := by rw [hPj1_eq, hlen_rcj]; omega
          ⟨hS_eq ▸ hR4, by omega, by dsimp only [lim3]; omega,
           by rw [hk4 (hp0 + 24) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hag34 hge3 _ _ _ hRsrk,
           by rw [hk4 (hp0 + 25) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hag34 hge3 _ _ _ hRck,
           Repr_mono_hb (S := atomicSig ℓ Pt) hge2 _ _ _ hRmks,
           fun x hx h24 h25 h26 h27 h28 h29 => (hk4 x (by omega) h26 h27 h28 h29).trans (hk3 x hx h24 h25 h29)⟩) (by omega)
    have hb5L := DetB.len_eq (len' := 601) (det_seq hb1234 hRLAll (fun _ _ _ h => h.1)) rfl
    have hb5C := DetB.len_eq (len' := 618) (det_seq hb5L hRCore
      (fun _ _ ⟨⟨_, _, _, hm22_0, _, _, _, ⟨_, _, _, ts0, hhc0, _, hm23_0, hInv0⟩, _⟩, hh0⟩ ⟨⟨_, hge4, hle4, _, _, _, hk4⟩, ⟨hR5, hm5, hh5, hD5, hE5, hP5, hF5, hu5_5⟩⟩ =>
        have htl := tailListInv_tail_lt (by rwa [hhc0.symm.trans hh0] at hInv0)
        have hm23_4 := (hk4 (hp0 + 23) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hm23_0
        ⟨hR5, hh5.symm ▸ hle4, hh5.symm ▸ hge4, hD5.trans (congrFun hm5.symm _), hE5.trans (congrFun hm5.symm _), hP5.trans (congrFun hm5.symm _), hF5.trans (congrFun hm5.symm _),
         by rw [hu5_5, hk4 (hp0 + 22) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hm22_0],
         by rw [hm5, hm23_4]; exact htl.1, by rw [hm5, hm23_4]; exact htl.2⟩)) rfl
    have hb5S := DetB.len_eq (len' := 634) (det_seq hb5C hRS12 (fun _ _ _ ⟨_, h⟩ => h.1)) rfl
    have hAllB := DetB.len_eq (len' := 668) (det_seq hb5S hgChk (fun _ _ _ ⟨⟨_, _, _, _, hu5_c, _⟩, ⟨hR_s, hm_s, _, _⟩⟩ => ⟨hR_s, by rw [hm_s, Function.update_self, hu5_c]⟩)) rfl
    refine ⟨_, hAllB.mono' (fun _ h => h)
      (fun c _ ⟨⟨_, _, hm20_0, _, _, _, _, ⟨_, e_los0, cells0, ts0, hhc0, _, hm23_0, hInv0⟩, hmod0⟩, hh0⟩
        ⟨⟨⟨⟨⟨_, hge3, hle3, hRsrk, hRck, hRmks, hk4⟩, ⟨_, hm5, hh5, _⟩⟩, ⟨_, hH_c, hxF_c, hu5_c, hm_c⟩⟩, ⟨_, hm_s, hH_s, _⟩⟩, ⟨hR_8, hm_8, hH_8, hu3, hu4⟩⟩ _ => ?_)
      (by simp only [tBRC, hk, ↓reduceDIte, fRC, rc_j, j]; omega)⟩
    have hInv0' : TailListInv w (@sEnc (atomicSig ℓ Pt) _) (drRecvChainT (ℓ := ℓ) (Pt := Pt)) (hp0 + 30) h_in ((rcs5.take j).map evalRecvChain) e_los0 cells0 ts0 hp_cur c.data.mem := by rwa [hhc0.symm.trans hh0] at hInv0
    obtain ⟨htl1, htl2⟩ := tailListInv_tail_lt hInv0'
    let c4 := gMks (gCk (gSrk (execs [.const u5 1, .bin .add xS xS u5] c)))
    let h3 := c4.data.regs regHp; let m4 := c4.data.mem
    have hk4' : ∀ x, x < hp_cur → x ≠ hp0 + 24 → x ≠ hp0 + 25 → x ≠ hp0 + 26 → x ≠ hp0 + 27 → x ≠ hp0 + 28 → x ≠ hp0 + 29 → m4 x = c.data.mem x := hk4
    have hh3_ge : hp_cur ≤ h3 := hge3; have hh3_le : h3 ≤ lim3 := hle3
    have hm23_eq := (congrFun hm5 (hp0 + 23)).trans ((hk4' (hp0 + 23) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hm23_0)
    have hm_tot := hm_8.trans hm_s; rw [hm_c, hm23_eq, hxF_c, hu5_c, hm5, hh5] at hm_tot
    change _ = Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update m4
      h3 (m4 (hp0 + 25))) (h3 + 1) (m4 (hp0 + 26))) (h3 + 2) (m4 (hp0 + 24))) (h3 + 3) h3) (h3 + 4) (h3 + 2)) ts0 (h3 + 4)) (h3 + 5) 0) (hp0 + 23) (h3 + 5)) (hp0 + 22) (j + 1) at hm_tot
    let m_pair := Function.update (Function.update (Function.update (Function.update m4 h3 (m4 (hp0 + 25))) (h3 + 1) (m4 (hp0 + 26))) (h3 + 2) (m4 (hp0 + 24))) (h3 + 3) h3
    have hInv_mid := tailListInv_transfer hInv0' (m1 := m_pair) (fun x _ hx2 => by dsimp only [m_pair]; upd_ne; exact hk4 x hx2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) le_rfl
    have hag_rc : AgreeOn hp_cur h3 m4 m_pair := fun x _ hx2 => by dsimp only [m_pair]; upd_ne
    have hR_rc : Repr w (@sEnc (atomicSig ℓ Pt) _) hp_cur (h3 + 4) m_pair (drRecvChainT (ℓ := ℓ) (Pt := Pt)) (evalRecvChain rc_j) (h3 + 2) :=
      ⟨by omega, by omega, le_rfl,
       by dsimp only [m_pair]; upd_ne; exact Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hag_rc (by omega) _ _ _ hRsrk,
       by dsimp only [m_pair]; upd_ne
          exact ⟨by omega, by omega, by omega,
            by upd_ne; exact Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hag_rc (by omega) _ _ _ hRck,
            by upd_ne; exact Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hag_rc (by omega) _ _ _ hRmks⟩⟩
    have hj_next : rcs5.length - k = j + 1 := by omega
    have htake_next : (rcs5.take (j + 1)).map (evalRecvChain (ℓ := ℓ) (Pt := Pt)) = (rcs5.take j).map (evalRecvChain (ℓ := ℓ) (Pt := Pt)) ++ [evalRecvChain (ℓ := ℓ) (Pt := Pt) rc_j] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some, List.map_append, List.map_singleton]
    have hchk_next := (hrc_chk (j + 1) (by omega)).2
    refine ⟨by omega, hj_next ▸ hR_8,
      by rw [hm_tot]; upd_ne; rw [hk4' (hp0 + 20) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hm20_0],
      by rw [hm_tot, hj_next]; upd_ne, fun hz => by rw [hu3]; exact hchk_next.1 (by omega), fun hp => by rw [hu3]; exact hchk_next.2 (by omega), hu4,
      ⟨h3 + 6, e_los0 ++ [hp_cur], cells0 ++ [h3 + 4], h3 + 5, by rw [hH_8, hH_s, hH_c, hh5], by rw [hj_next, hsum_step]; omega,
        by rw [hm_tot]; upd_ne,
        by rw [hj_next, htake_next]
           exact tailListInv_snoc hInv_mid (by omega) hR_rc (by rw [hm_tot]; upd_ne) (by rw [hm_tot]; upd_ne)
             (fun x _ _ hne_ts => by rw [hm_tot]; repeat (first | rw [Function.update_of_ne hne_ts] | rw [Function.update_of_ne (by omega)]))⟩,
      fun x hx h20 hsp => by
        rw [hm_tot]; rcases hsp with hlt22 | hge30 <;> (upd_ne; rw [hk4' x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hmod0 x hx h20 (by omega))⟩
  obtain ⟨_, hgLoop⟩ := det_loop_var (spec := spec) (w := w) (M := M) (p := p) (.eq u3 u4)
    (RcReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 rcs5 m0 m_in q0 bs_all) tBRC hbr hj
    (fun _ _ pc' hI => ⟨hI.1, readSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ _ ⟨_, _, _, _, hu3_0, _, hu4, _⟩ => by simp [condHolds, hu3_0 rfl, hu4])
    (fun k _ _ ⟨_, _, _, _, _, hu3_p, hu4, _⟩ => by simp [condHolds, hu4, Nat.ne_of_gt (hu3_p (Nat.succ_pos k))]) hBody rcs5.length
  let P_take5 := (rcs5.flatMap fun rc => true :: BitCodec.encode rc).length
  obtain ⟨_, hFC⟩ := tailListFinishCore_det (spec := spec) (M := M) (o + 735) dst 20 22 hbFin fp hp0 a (S0 + P_take5) h_in rcs5.length m0 q0 bs_all hw (by omega) (by omega) hd_fp hfh0 hhp0_h
  have hgFin : DetB (spec := spec) w M p (o + 735) 17 (RcReadInv (ℓ := ℓ) (Pt := Pt) w dst fp hp0 a h_in S0 rcs5 m0 m_in q0 bs_all 0) _
      (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + P_take5) c' ∧ h_in ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ h_in + 2 + (rcs5.map (rcWords w)).sum ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) (c'.data.regs regHp) c'.data.mem (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))) (rcs5.map evalRecvChain) (c'.data.mem (hp0 + 20)) ∧
        StageMod hp0 20 h_in m_in c'.data.mem) 17 :=
    hFC.mono' (fun _ ⟨_, hR0, hm20, hm22, _⟩ => ⟨by simpa only [Nat.sub_zero, List.take_length] using hR0, hm20, by simpa using hm22⟩)
      (fun _ _ ⟨_, _, hm20_0, _, _, _, _, ⟨_, _, _, _, hhc_f, hle_f, _, hInv0⟩, hmod0⟩ ⟨hR_f, hH_f, hm_f⟩ => by
        simp only [Nat.sub_zero, List.take_length] at hle_f hInv0
        have hH_tot := hH_f.trans hhc_f
        have hf_len5 : Fits w (rcs5.map (evalRecvChain (ℓ := ℓ) (Pt := Pt))).length := by rw [List.length_map]; exact fits_mono (fits_two_pow_le hw (by norm_num : 5 < 2 ^ 16)) hrcs5_le
        refine ⟨hR_f, by rw [hH_tot]; have := hInv0.hhdr; omega, hH_tot ▸ hle_f, ?_, fun x hx h20 hsp => by rw [hm_f, Function.update_of_ne (by omega)]; exact hmod0 x hx h20 hsp⟩
        rw [hm_f, Function.update_of_ne (by omega), hm20_0, hH_tot, ← hm_f]
        exact tailListInv_finish hInv0 hf_len5 (by rw [hm_f, Function.update_self]; simp) (fun x hne => by rw [hm_f, Function.update_of_ne hne])) le_rfl
  have hltv := loopTimeVar_list rcs5 fRC (fun rc => 3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum) (fun _ => by simp only [fRC]; omega) rcs5.length le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hltv
  exact ⟨_, (det_chain_le (det_chain hgInit hgLoop (ltot := 735)) hgFin (ltot := 752)
    (ttot := 100 + ((rcs.take 5).map fun rc => 3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum).sum)
    (ht := by dsimp only [tBRC, rcs5] at hltv ⊢; omega)).mono' (fun _ h => h)
    (fun _ _ ⟨_, hm0, hh0⟩ ⟨hR_f, hge_f, hle_f, hRepr_f, hmod_f⟩ => ⟨hR_f, hh0 ▸ hge_f, by rw [hh0]; omega, hRepr_f, by rw [hh0, hm0]; exact hmod_f⟩) le_rfl⟩

/-! ### 8.4 `skipRcTailCode` (`184` instrs) & full `readRcsStageCode` (`936` instrs) -/

@[expose] def skipMkCtrCode : List (RAMInstr numRegs) := [.const u4 1, .const u5 5, .bin .shiftLeft u4 u4 u5, .bin .add xS xS u4]
@[expose] def skipMkBodyCode (oMB : Nat) : List (RAMInstr numRegs) := [.const u5 1, .bin .add xS xS u5] ++ skipBytesTailCode (oMB + 2) ++ skipMkCtrCode ++ skipTagCheckCode
@[expose] def skipMkLoop (oML : Nat) : List (RAMInstr numRegs) := .branch (.eq u3 u4) (oML + 80) :: skipMkBodyCode (oML + 1) ++ [.jump oML]
@[expose] def skipMksCode (oM : Nat) : List (RAMInstr numRegs) := skipTagCheckCode ++ skipMkLoop (oM + 22) ++ [.const u5 1, .bin .add xS xS u5]
@[expose] def skipRcSrkCode : List (RAMInstr numRegs) := [.const u4 1, .const u5 8, .bin .shiftLeft u5 u4 u5, .bin .add u5 u5 u4, .bin .add xS xS u5]
@[expose] def skipRcCkRestCode : List (RAMInstr numRegs) := [.const u4 9, .const u5 5, .bin .shiftLeft u4 u4 u5, .bin .mul u4 u4 u3, .bin .add xS xS u4]
@[expose] def skipRcBodyCode (oRB : Nat) : List (RAMInstr numRegs) := skipRcSrkCode ++ readBitCode ++ skipRcCkRestCode ++ skipMksCode (oRB + 32) ++ skipTagCheckCode
@[expose] def skipRcLoop (oRL : Nat) : List (RAMInstr numRegs) := .branch (.eq u3 u4) (oRL + 160) :: skipRcBodyCode (oRL + 1) ++ [.jump oRL]
@[expose] def skipRcTailCode (o : Nat) : List (RAMInstr numRegs) := skipTagCheckCode ++ skipRcLoop (o + 22) ++ [.const u5 1, .bin .add xS xS u5]
@[expose] def readRcsStageCode (dst o : Nat) : List (RAMInstr numRegs) := readRcsTake5Code dst o ++ skipRcTailCode (o + 752)

@[simp] theorem skipMkCtrCode_length : skipMkCtrCode.length = 4 := rfl
@[simp] theorem skipMkBodyCode_length (oMB : Nat) : (skipMkBodyCode oMB).length = 78 := by simp [skipMkBodyCode]
@[simp] theorem skipMkLoop_length (oML : Nat) : (skipMkLoop oML).length = 80 := by simp [skipMkLoop]
@[simp] theorem skipMksCode_length (oM : Nat) : (skipMksCode oM).length = 104 := by simp [skipMksCode]
@[simp] theorem skipRcSrkCode_length : skipRcSrkCode.length = 5 := rfl
@[simp] theorem skipRcCkRestCode_length : skipRcCkRestCode.length = 5 := rfl
@[simp] theorem skipRcBodyCode_length (oRB : Nat) : (skipRcBodyCode oRB).length = 158 := by simp [skipRcBodyCode]
@[simp] theorem skipRcLoop_length (oRL : Nat) : (skipRcLoop oRL).length = 160 := by simp [skipRcLoop]
@[simp] theorem skipRcTailCode_length (o : Nat) : (skipRcTailCode o).length = 184 := by simp [skipRcTailCode]
@[simp] theorem readRcsStageCode_length (dst o : Nat) : (readRcsStageCode dst o).length = 936 := by simp [readRcsStageCode]

set_option linter.unusedSimpArgs false in
private theorem skipMks_det (oM dst : Nat) (hb : BlockAt p oM (skipMksCode oM))
    (fp hp0 a S0 : Nat) (mks : List MessageKeyGenerator) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (hw : 16 ≤ w)
    (hS_end : S0 + (BitCodec.encode mks).length ≤ bs_all.length)
    (hmks_eq : ∀ t (ht : t < (BitCodec.encode mks).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode mks)[t]'ht)
    (hfL : Fits w bs_all.length) (hfh0 : Fits w hp0) :
    ∃ g, DetB (spec := spec) w M p oM 104 (ReadSt w dst fp hp0 a m0 q0 bs_all S0) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode mks).length) c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp)
      (25 + (mks.map fun mk => 100 + 26 * mk.seed.length).sum) := by
  have henc := encodeList_eq_flatMap mks
  simpa only [← henc] using skipList_det (spec := spec) (M := M) oM dst 78 (skipMkBodyCode (oM + 23)) (skipMkBodyCode_length _) hb
    fp hp0 a S0 mks m0 q0 bs_all hw (by rwa [← henc]) (fun t ht => (hmks_eq t (by rwa [henc])).trans (by congr 1)) hfL hfh0
    (fun mk => 53 + 26 * mk.seed.length) (fun mk => 100 + 26 * mk.seed.length) (fun _ => by omega)
    (fun m_in h_in j hj_lt hbody hmk_str hSPj1_lt => by
      set mk_j := mks[j]'hj_lt; have hlen_seed := encode_bytes_len mk_j.seed; have hlen_ctr := encode_bv_length mk_j.counter
      have hlen_mkj : (BitCodec.encode (mks[j]'hj_lt)).length = 9 * mk_j.seed.length + 33 := by
        change (BitCodec.encode mk_j.seed ++ BitCodec.encode mk_j.counter).length = _; rw [List.length_append, hlen_seed, hlen_ctr]
      let Pj := ((mks.take j).flatMap fun mk => true :: BitCodec.encode mk).length
      let Pj1 := ((mks.take (j + 1)).flatMap fun mk => true :: BitCodec.encode mk).length
      have hPj1_eq : Pj1 = Pj + 1 + (BitCodec.encode (mks[j]'hj_lt)).length := by simp only [Pj1, Pj, take_succ_flatMap _ mks j hj_lt, List.length_append, List.length_cons]; omega
      let oMB := oM + 23
      have h1 := stepXS1_det (spec := spec) (M := M) oMB dst hbody.left.left.left fp hp0 a (S0 + Pj) m0 q0 bs_all hw (fits_mono hfL (by omega))
      obtain ⟨_, hg2⟩ := skipBytesTail_det (spec := spec) (M := M) (oMB + 2) dst hbody.left.left.right fp hp0 a (S0 + Pj + 1) mk_j.seed.length m0 q0 bs_all hw (by omega)
        (fun r hr => by
          have h1' : bs_all[S0 + Pj + 1 + 9 * r]'(by omega) = (BitCodec.encode mk_j.seed ++ BitCodec.encode mk_j.counter)[9 * r]'(by rw [List.length_append, hlen_seed, hlen_ctr]; omega) := (hmk_str (9 * r) (by omega)).trans (by congr 1)
          rw [h1', List.getElem_append_left (by rw [hlen_seed]; omega)]; exact encode_bytes_tag mk_j.seed r hr)
        (by have h1' : bs_all[S0 + Pj + 1 + 9 * mk_j.seed.length]'(by omega) = (BitCodec.encode mk_j.seed ++ BitCodec.encode mk_j.counter)[9 * mk_j.seed.length]'(by rw [List.length_append, hlen_seed, hlen_ctr]; omega) := (hmk_str _ (by omega)).trans (by congr 1)
            rw [h1', List.getElem_append_left (by rw [hlen_seed]; omega)]; exact encode_bytes_term mk_j.seed) hfL hfh0
      have h3 : DetB (spec := spec) w M p (oMB + 52) 4 (ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj + 1 + 9 * mk_j.seed.length + 1)) (execs skipMkCtrCode)
          (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj1) c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp) 4 :=
        (det_rd_noS (spec := spec) (M := M) (P := fun _ => True) (Q := fun _ _ => True) skipMkCtrCode 4
          (by simpa only [List.length_append, List.length_cons, List.length_nil, skipBytesTailCode_length, Nat.add_assoc] using hbody.left.right)
          w dst fp hp0 a (S0 + Pj + 1 + 9 * mk_j.seed.length + 1) (S0 + Pj1) m0 q0 bs_all
          (fun _ hR _ => by gsafe [skipMkCtrCode, hR.s]; exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), fits_mono hfL (by omega)⟩)
          (fun _ hR _ => by gsimp [skipMkCtrCode, hR.s]; rw [hPj1_eq, hlen_mkj]; omega) (fun _ _ _ => trivial)).mono' (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) le_rfl
      obtain ⟨_, hg4⟩ := skipTagCheck_det (spec := spec) (M := M) (oMB + 56) dst
        (by simpa only [List.length_append, List.length_cons, List.length_nil, skipBytesTailCode_length, skipMkCtrCode_length, Nat.add_assoc] using hbody.right)
        fp hp0 a (S0 + Pj1) m0 q0 bs_all hw hSPj1_lt hfL hfh0
      have hAll := DetB.len_eq (len' := 78) (det_seq (DetB.len_eq (len' := 56) (det_seq (DetB.len_eq (len' := 52) (det_seq h1 hg2 (fun _ _ _ h => h.1)) rfl) h3 (fun _ _ _ ⟨_, h⟩ => h.1)) rfl) hg4 (fun _ _ _ ⟨_, h⟩ => h.1)) rfl
      exact ⟨_, hAll.mono' (fun _ h => h.1) (fun _ _ ⟨_, hm0, hh0⟩ ⟨⟨⟨⟨_, hm1, hH1⟩, ⟨_, hm2, hk2⟩⟩, ⟨_, hm3, hH3⟩⟩, ⟨hR4, hm4, hu3, hu4, hk4⟩⟩ =>
        ⟨hR4, hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))), (hk4 regHp (by decide)).trans (hH3.trans ((hk2 regHp (by decide) (by decide)).trans (hH1.trans hh0))), hu3, hu4⟩) (by omega)⟩)

set_option linter.unusedSimpArgs false in
private theorem skipRcTail_det (o dst : Nat) (hb : BlockAt p o (skipRcTailCode o))
    (fp hp0 a S0 : Nat) (rcs_rem : List ReceiverChain) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (hw : 16 ≤ w)
    (hS_end : S0 + ((rcs_rem.flatMap fun rc => true :: BitCodec.encode rc) ++ [false]).length ≤ bs_all.length)
    (hrem_eq : ∀ t (ht : t < ((rcs_rem.flatMap fun rc => true :: BitCodec.encode rc) ++ [false]).length),
      bs_all[S0 + t]'(by omega) = (((rcs_rem.flatMap fun rc => true :: BitCodec.encode rc) ++ [false]))[t]'ht)
    (hfL : Fits w bs_all.length) (hfh0 : Fits w hp0) :
    ∃ g, DetB (spec := spec) w M p o 184 (ReadSt w dst fp hp0 a m0 q0 bs_all S0) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + ((rcs_rem.flatMap fun rc => true :: BitCodec.encode rc) ++ [false]).length) c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp)
      (25 + (rcs_rem.map fun rc => 200 + (rc.messageKeys.map fun mk => 100 + 26 * mk.seed.length).sum).sum) :=
  skipList_det (spec := spec) (M := M) o dst 158 (skipRcBodyCode (o + 23)) (skipRcBodyCode_length _) hb
    fp hp0 a S0 rcs_rem m0 q0 bs_all hw hS_end hrem_eq hfL hfh0
    (fun rc => 79 + (rc.messageKeys.map fun mk => 100 + 26 * mk.seed.length).sum)
    (fun rc => 200 + (rc.messageKeys.map fun mk => 100 + 26 * mk.seed.length).sum) (fun _ => by omega)
    (fun m_in h_in j hj_lt hbody hrc_str hSPj1_lt => by
      set rc_j := rcs_rem[j]'hj_lt; have hlen_srk := encode_publicKey_len rc_j.senderRatchetKey
      have hck_f : (BitCodec.encode rc_j.chainKey).length = 1 + 288 * (if rc_j.chainKey.isSome then 1 else 0) ∧
          ∃ h0 : 0 < (BitCodec.encode rc_j.chainKey).length, (BitCodec.encode rc_j.chainKey)[0]'h0 = rc_j.chainKey.isSome := by
        cases rc_j.chainKey with
        | none => exact ⟨rfl, ⟨by decide, rfl⟩⟩
        | some ck =>
          have hl : (BitCodec.encode (some ck)).length = 289 := by
            change (true :: (BitCodec.encode ck.key ++ BitCodec.encode ck.index)).length = 289
            rw [List.length_cons, List.length_append, encode_bv_length, encode_bv_length]
          exact ⟨by rw [hl]; rfl, ⟨by rw [hl]; omega, rfl⟩⟩
      let lCk := (BitCodec.encode rc_j.chainKey).length; let lMks := (BitCodec.encode rc_j.messageKeys).length; let ckTag := rc_j.chainKey.isSome
      have hck_eq : lCk = 1 + 288 * (if ckTag then 1 else 0) := hck_f.1
      have hlen_rcj : (BitCodec.encode (rcs_rem[j]'hj_lt)).length = 256 + lCk + lMks := by
        change (BitCodec.encode rc_j.senderRatchetKey ++ (BitCodec.encode rc_j.chainKey ++ BitCodec.encode rc_j.messageKeys)).length = _
        rw [List.length_append, List.length_append, hlen_srk]; dsimp only [lCk, lMks]; omega
      let Pj := ((rcs_rem.take j).flatMap fun rc => true :: BitCodec.encode rc).length
      let Pj1 := ((rcs_rem.take (j + 1)).flatMap fun rc => true :: BitCodec.encode rc).length
      have hPj1_eq : Pj1 = Pj + 1 + (BitCodec.encode (rcs_rem[j]'hj_lt)).length := by simp only [Pj1, Pj, take_succ_flatMap _ rcs_rem j hj_lt, List.length_append, List.length_cons]; omega
      let oRB := o + 23
      have h1 : DetB (spec := spec) w M p oRB 5 (ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj)) (execs skipRcSrkCode)
          (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj + 257) c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp) 5 :=
        (det_rd_noS (spec := spec) (M := M) (P := fun _ => True) (Q := fun _ _ => True) skipRcSrkCode 5 hbody.left.left.left.left
          w dst fp hp0 a (S0 + Pj) (S0 + Pj + 257) m0 q0 bs_all
          (fun _ hR _ => by gsafe [skipRcSrkCode, hR.s]; exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), fits_mono hfL (by omega)⟩)
          (fun _ hR _ => by gsimp [skipRcSrkCode, hR.s]; rw [show (1 : Nat) <<< 8 + 1 = 257 by decide]) (fun _ _ _ => trivial)).mono' (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) le_rfl
      have hS257_lt : S0 + Pj + 257 < bs_all.length := by omega
      have hck_bit : bs_all[S0 + Pj + 257]'hS257_lt = ckTag := by
        have hb' : bs_all[S0 + Pj + 257]'hS257_lt = (BitCodec.encode rc_j.senderRatchetKey ++ (BitCodec.encode rc_j.chainKey ++ BitCodec.encode rc_j.messageKeys))[256]'(by rw [List.length_append, List.length_append, hlen_srk]; dsimp only [lCk, lMks] at *; omega) :=
          ((getElem_idx_eq bs_all (by omega) hS257_lt).trans (hrc_str 256 (by omega))).trans (by congr 1)
        rw [hb', List.getElem_append_right (by rw [hlen_srk])]; simp only [hlen_srk, Nat.sub_self]; rw [List.getElem_append_left hck_f.2.1]; exact hck_f.2.2
      obtain ⟨_, hg2⟩ := readBit_det (spec := spec) (M := M) (oRB + 5) dst (by simpa only [skipRcSrkCode_length] using hbody.left.left.left.right) fp hp0 a m0 q0 bs_all (S0 + Pj + 257) hw hS257_lt hfL hfh0
      have h3 : DetB (spec := spec) w M p (oRB + 27) 5
          (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj + 257 + 1) c ∧ c.data.regs u3 = (if ckTag then 1 else 0)) (execs skipRcCkRestCode)
          (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + Pj + 257 + lCk) c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp) 5 :=
        (det_rd_noS (spec := spec) (M := M) (P := fun c => c.data.regs u3 = (if ckTag then 1 else 0)) (Q := fun _ _ => True) skipRcCkRestCode 5
          (by simpa only [List.length_append, skipRcSrkCode_length, readBitCode_length, Nat.add_assoc] using hbody.left.left.right)
          w dst fp hp0 a (S0 + Pj + 257 + 1) (S0 + Pj + 257 + lCk) m0 q0 bs_all
          (fun _ hR hu3 => by
            have hb01 : (if ckTag then 1 else 0) ≤ 1 := by split <;> omega
            gsafe [skipRcCkRestCode, hR.s, hu3]
            exact ⟨fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num),
              fits_mono (fits_two_pow_le hw (by norm_num : 288 < 2 ^ 16)) (le_trans (Nat.mul_le_mul_left _ hb01) (by omega)), fits_mono hfL (by omega)⟩)
          (fun _ hR hu3 => by gsimp [skipRcCkRestCode, hR.s, hu3]; omega) (fun _ _ _ => trivial)).mono' (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) le_rfl
      obtain ⟨_, hg4⟩ := skipMks_det (spec := spec) (M := M) (oRB + 32) dst
        (by simpa only [List.length_append, skipRcSrkCode_length, readBitCode_length, skipRcCkRestCode_length, Nat.add_assoc] using hbody.left.right)
        fp hp0 a (S0 + Pj + 257 + lCk) rc_j.messageKeys m0 q0 bs_all hw (by omega)
        (fun t ht => by
          have hb' : bs_all[S0 + Pj + 257 + lCk + t]'(by omega) = (BitCodec.encode rc_j.senderRatchetKey ++ (BitCodec.encode rc_j.chainKey ++ BitCodec.encode rc_j.messageKeys))[256 + lCk + t]'(by rw [List.length_append, List.length_append, hlen_srk]; dsimp only [lCk, lMks] at *; omega) :=
            ((getElem_idx_eq bs_all (by omega) (by omega)).trans (hrc_str (256 + lCk + t) (by omega))).trans (by congr 1)
          rw [hb', List.getElem_append_right (by rw [hlen_srk]; omega)]; simp only [hlen_srk, show 256 + lCk + t - 256 = lCk + t by omega]
          rw [List.getElem_append_right (by dsimp only [lCk]; omega)]; dsimp only [lCk]; simp [Nat.add_sub_cancel_left]) hfL hfh0
      obtain ⟨_, hg5⟩ := skipTagCheck_det (spec := spec) (M := M) (oRB + 136) dst
        (by simpa only [List.length_append, skipRcSrkCode_length, readBitCode_length, skipRcCkRestCode_length, skipMksCode_length, Nat.add_assoc] using hbody.right)
        fp hp0 a (S0 + Pj1) m0 q0 bs_all hw hSPj1_lt hfL hfh0
      have hS_eq : S0 + Pj + 257 + lCk + lMks = S0 + Pj1 := by rw [hPj1_eq, hlen_rcj]; omega
      have hAll := DetB.len_eq (len' := 158) (det_seq
        (DetB.len_eq (len' := 136) (det_seq
          (DetB.len_eq (len' := 32) (det_seq (DetB.len_eq (len' := 27) (det_seq h1 hg2 (fun _ _ _ h => h.1)) rfl) h3 (fun _ _ _ ⟨_, hR2, _, hu3, _⟩ => ⟨hR2, hu3.trans (by rw [hck_bit])⟩)) rfl)
          hg4 (fun _ _ _ ⟨_, h⟩ => h.1)) rfl)
        hg5 (fun _ _ _ ⟨_, hR4, _⟩ => by dsimp only [lMks] at hS_eq; rwa [← hS_eq])) rfl
      exact ⟨_, hAll.mono' (fun _ h => h.1) (fun _ _ ⟨_, hm0, hh0⟩ ⟨⟨⟨⟨⟨_, hm1, hh1⟩, ⟨_, hm2, _, hk2⟩⟩, ⟨_, hm3, hh3⟩⟩, ⟨_, hm4, hh4⟩⟩, ⟨hR5, hm5, hu3, hu4, hk5⟩⟩ =>
        ⟨hR5, hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))),
         (hk5 regHp (by decide)).trans (hh4.trans (hh3.trans ((hk2 regHp (by decide) (by decide)).trans (hh1.trans hh0)))), hu3, hu4⟩) (by omega)⟩)

set_option linter.unusedSimpArgs false in
theorem readRcsStage_det {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o dst hp_lim : Nat) (hb : BlockAt p o (readRcsStageCode dst o))
    (fp hp0 a S0 : Nat) (rcs : List ReceiverChain) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool) (hw : 16 ≤ w)
    (hfmks : ∀ rc ∈ rcs.take 5, Fits w rc.messageKeys.length)
    (hS_end : S0 + (BitCodec.encode rcs).length ≤ bs_all.length)
    (hrcs_eq : ∀ t (ht : t < (BitCodec.encode rcs).length), bs_all[S0 + t]'(by omega) = (BitCodec.encode rcs)[t]'ht)
    (hfL : Fits w bs_all.length) (hfh : Fits w (hp_lim + 2 + ((rcs.take 5).map (rcWords w)).sum + 30)) :
    ∃ g, DetB (spec := spec) w M p o 936
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S0 c ∧ c.data.regs regHp ≤ hp_lim) g
      (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all (S0 + (BitCodec.encode rcs).length) c' ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + (2 + ((rcs.take 5).map (rcWords w)).sum) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) (c'.data.regs regHp) c'.data.mem (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))) ((rcs.take 5).map evalRecvChain) (c'.data.mem (hp0 + 20)) ∧
        StageMod hp0 20 (c.data.regs regHp) c.data.mem c'.data.mem)
      (125 + ((rcs.take 5).map fun rc => 3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum).sum +
        ((rcs.drop 5).map fun rc => 200 + (rc.messageKeys.map fun mk => 100 + 26 * mk.seed.length).sum).sum) := by
  by_cases hhp_lim : hp0 ≤ hp_lim
  swap; · exact det_vac_of fun _ ⟨hR, hle⟩ => hhp_lim (by have := hR.hp; omega)
  have henc : BitCodec.encode rcs = ((rcs.take 5).flatMap fun rc => true :: BitCodec.encode rc) ++ (((rcs.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++ [false]) := by
    rw [encodeList_eq_flatMap rcs]; conv_lhs => rw [← List.take_append_drop 5 rcs, List.flatMap_append]; simp only [List.append_assoc]
  let P_take5 := ((rcs.take 5).flatMap fun rc => true :: BitCodec.encode rc).length
  have hlen_rcs : (BitCodec.encode rcs).length = P_take5 + (((rcs.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++ [false]).length := by rw [henc, List.length_append]
  obtain ⟨_, hg1⟩ := readRcsTake5_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) o dst hp_lim hb.left fp hp0 a S0 rcs m0 q0 bs_all hw hfmks hS_end hrcs_eq hfL hfh
  obtain ⟨_, hg2⟩ := skipRcTail_det (spec := spec) (M := M) (o + 752) dst (by simpa only [readRcsTake5Code_length] using hb.right)
    fp hp0 a (S0 + P_take5) (rcs.drop 5) m0 q0 bs_all hw (by dsimp only [P_take5] at hlen_rcs ⊢; omega)
    (fun t ht => by
      have hb' := (getElem_idx_eq bs_all (by omega : S0 + P_take5 + t = S0 + (P_take5 + t)) (by omega)).trans (hrcs_eq (P_take5 + t) (by omega))
      rw [hb']; have hg : (BitCodec.encode rcs)[P_take5 + t]'(by omega) =
          (((rcs.take 5).flatMap fun rc => true :: BitCodec.encode rc) ++ (((rcs.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++ [false]))[P_take5 + t]'(by rw [← henc]; omega) := by congr 1
      rw [hg, List.getElem_append_right (by dsimp only [P_take5]; omega)]
      exact getElem_idx_eq _ (by dsimp only [P_take5]; omega) (by dsimp only [P_take5]; omega))
    hfL (fits_mono hfh (by omega))
  exact ⟨_, (DetB.len_eq (len' := 936) (det_seq hg1 hg2 (fun _ _ _ h => h.1)) rfl).mono' (fun _ h => h)
    (fun _ _ _ ⟨⟨_, hge1, hle1, hRepr1, hmod1⟩, ⟨hR2, hm2, hH2⟩⟩ =>
      ⟨by rwa [show S0 + P_take5 + (((rcs.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++ [false]).length = S0 + (BitCodec.encode rcs).length by dsimp only [P_take5] at hlen_rcs ⊢; omega] at hR2,
       hH2.symm ▸ hge1, hH2.symm ▸ hle1, hm2.symm ▸ hH2.symm ▸ hRepr1, fun x hx h20 hsp => by rw [hm2]; exact hmod1 x hx h20 hsp⟩) (by omega)⟩

end SplitStageRcs

/-! ## 9. Spine wiring (`splitFinCode`), full `ghostStateSplitFin`, `wideSum = 0`, and `InlineTbl` -/

section SplitFin

theorem ghostSplitEval_eq {ℓ : Nat} {Pt : Type} (g : GhostState (List (BitVec 8))) :
    let st := g.session
    ghostSplitEval (ℓ := ℓ) (Pt := Pt) g =
      (partyToBool g.party, (st.sessionVersion, (st.localIdentity, (st.remoteIdentity, (st.rootKey,
        (st.previousCounter, (st.pendingPreKey, (g.epoch, (g.chainEpochs,
          (st.senderChain.map evalSenderChain, ((st.receiverChains.take 5).map evalRecvChain, st.pqRatchetState))))))))))) := by
  unfold ghostSplitEval; dsimp only []; congr 1

theorem valFitsW_ghostSplitEval {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w : Nat} {g : GhostState (List (BitVec 8))}
    (hVF : ValFitsW w (@sEnc (atomicSig ℓ Pt) _) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval (ℓ := ℓ) (Pt := Pt) g)) :
    Fits w g.epoch ∧ Fits w g.chainEpochs.length ∧ (∀ e ∈ g.chainEpochs, Fits w e) ∧
    (∀ rc ∈ g.session.receiverChains.take 5, Fits w rc.messageKeys.length) ∧ Fits w (BitCodec.encode g.session.pqRatchetState).length := by
  rw [ghostSplitEval_eq] at hVF
  obtain ⟨_, _, _, _, _, _, _, hf_ep, ⟨hf_cel, hf_ce⟩, _, ⟨_, hf_rcs⟩, hf_pq⟩ := hVF
  refine ⟨hf_ep, hf_cel, hf_ce, fun rc hrc => ?_, hf_pq⟩
  simpa only [evalRecvChain, List.length_map] using (hf_rcs _ (List.mem_map_of_mem hrc)).2.2.1

theorem rcWords_sum_le_extra {w : Nat} (hw : 16 ≤ w) (l : List ReceiverChain) :
    (l.map (rcWords w)).sum ≤ (l.map fun rc => 3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum).sum := by
  induction l with
  | nil => simp
  | cons rc l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := rcWords_le hw rc
    have h2 : 24 * rc.messageKeys.length ≤ (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum := by
      induction rc.messageKeys with
      | nil => simp
      | cons mk mks ihm => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]; omega
    omega

theorem cEps_words_le_extra (l : List Nat) : 2 * l.length ≤ (l.map fun e => 39 * (bits e / 4) + 210).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]; omega

@[expose] def wireLinkStepCode : List (RAMInstr numRegs) := [.bin .add u2 u1 u4, .bin .add u1 u1 u5, .store u2 u1]

/-- Wire the 10 spine link cells `mem[hp0 + 2*k + 1] := hp0 + 2*(k + 1)` (`k = 0..9`, `35` instrs). -/
@[expose] def splitFinCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 dst, .bin .add u1 regFp u1, .load u1 u1, .const u4 1, .const u5 2] ++
  wireLinkStepCode ++ wireLinkStepCode ++ wireLinkStepCode ++ wireLinkStepCode ++ wireLinkStepCode ++
  wireLinkStepCode ++ wireLinkStepCode ++ wireLinkStepCode ++ wireLinkStepCode ++ wireLinkStepCode

@[simp] theorem wireLinkStepCode_length : wireLinkStepCode.length = 3 := rfl
@[simp] theorem splitFinCode_length (dst : Nat) : (splitFinCode dst).length = 35 := rfl

/-- All 12 spine payload `Repr`s in `[hp0 + 30, h)` at `m (hp0 + slot)`. -/
@[expose] def AllSpineRepr {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (w hp0 h : Nat) (m : Nat → Nat) (g : GhostState (List (BitVec 8))) : Prop :=
  let st := g.session; let enc := @sEnc (atomicSig ℓ Pt) _
  Repr w enc (hp0 + 30) h m .bool (partyToBool g.party) (m (hp0 + 0)) ∧
  Repr w enc (hp0 + 30) h m (.base .u32) st.sessionVersion (m (hp0 + 2)) ∧
  Repr w enc (hp0 + 30) h m (.base .idKey) st.localIdentity (m (hp0 + 4)) ∧
  Repr w enc (hp0 + 30) h m (.opt (.base .idKey)) st.remoteIdentity (m (hp0 + 6)) ∧
  Repr w enc (hp0 + 30) h m (.base .bv256) st.rootKey (m (hp0 + 8)) ∧
  Repr w enc (hp0 + 30) h m (.base .u32) st.previousCounter (m (hp0 + 10)) ∧
  Repr w enc (hp0 + 30) h m .bool st.pendingPreKey (m (hp0 + 12)) ∧
  Repr w enc (hp0 + 30) h m .nat g.epoch (m (hp0 + 14)) ∧
  Repr w enc (hp0 + 30) h m (.list .nat) g.chainEpochs (m (hp0 + 16)) ∧
  Repr w enc (hp0 + 30) h m (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) (st.senderChain.map evalSenderChain) (m (hp0 + 18)) ∧
  Repr w enc (hp0 + 30) h m (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))) ((st.receiverChains.take 5).map evalRecvChain) (m (hp0 + 20)) ∧
  Repr w enc (hp0 + 30) h m (.base (.bytes 32)) st.pqRatchetState (m (hp0 + 21))

set_option linter.unusedSimpArgs false in
theorem splitFin_det {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (o dst hb_base : Nat) (hb : BlockAt p o (splitFinCode dst))
    (fp hp0 a S_end : Nat) (g : GhostState (List (BitVec 8))) (m0 : Nat → Nat) (q0 : Nat)
    (bs_all : List Bool) (hw : 16 ≤ w) (hhb0 : 0 < hb_base) (hhb_hp0 : hb_base ≤ hp0)
    (hd_fp : Fits w (fp + dst)) (hfh0 : Fits w (hp0 + 30)) :
    DetB (spec := spec) w M p o 35
      (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S_end c ∧ AllSpineRepr (ℓ := ℓ) (Pt := Pt) w hp0 (c.data.regs regHp) c.data.mem g)
      (execs (splitFinCode dst))
      (fun c c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.mem (fp + dst) = hp0 ∧ (∀ x, x < hp0 → x ≠ fp + dst → c'.data.mem x = m0 x) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base (c'.data.regs regHp) c'.data.mem
          (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval (ℓ := ℓ) (Pt := Pt) g) hp0) 35 := by
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (splitFinCode dst) o hb).mono'
    (fun c ⟨hR0, _⟩ => by
      gsafe [splitFinCode, wireLinkStepCode, List.cons_append, List.nil_append, hR0.fp, hR0.dst]
      refine ⟨fits_mono hd_fp (by omega), hd_fp, fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num), ?_⟩
      repeat (first | exact fits_mono hfh0 (by omega) | refine ⟨fits_mono hfh0 (by omega), ?_⟩))
    (fun c _ ⟨hR0, hAllR⟩ _ => ?_) le_rfl
  obtain ⟨hq0', hFp, hH_ge, _, _, _, _, _, hm_dst, hlow, _, ha_hp0, hfp_a⟩ := hR0
  have hdst_lt : fp + dst < hp0 := lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hfp_a) (le_trans (Nat.le_add_right a _) ha_hp0)
  set c' := execs (splitFinCode dst) c
  have hm_eq : c'.data.mem = Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update c.data.mem
        (hp0 + 1) (hp0 + 2)) (hp0 + 3) (hp0 + 4)) (hp0 + 5) (hp0 + 6)) (hp0 + 7) (hp0 + 8)) (hp0 + 9) (hp0 + 10))
        (hp0 + 11) (hp0 + 12)) (hp0 + 13) (hp0 + 14)) (hp0 + 15) (hp0 + 16)) (hp0 + 17) (hp0 + 18)) (hp0 + 19) (hp0 + 20) := by
    gsimp [c', splitFinCode, wireLinkStepCode, List.cons_append, List.nil_append, hFp, hm_dst, Nat.add_assoc]
  have hH_eq : c'.data.regs regHp = c.data.regs regHp := by gsimp [c', splitFinCode, wireLinkStepCode, List.cons_append, List.nil_append]
  have hnot_link : ∀ x, (∀ k : Fin 10, x ≠ hp0 + (2 * k.val + 1)) → c'.data.mem x = c.data.mem x := fun x hne => by
    rw [hm_eq]
    have h0 := hne ⟨0, by decide⟩; have h1 := hne ⟨1, by decide⟩; have h2 := hne ⟨2, by decide⟩; have h3 := hne ⟨3, by decide⟩; have h4 := hne ⟨4, by decide⟩
    have h5 := hne ⟨5, by decide⟩; have h6 := hne ⟨6, by decide⟩; have h7 := hne ⟨7, by decide⟩; have h8 := hne ⟨8, by decide⟩; have h9 := hne ⟨9, by decide⟩
    simp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9; repeat (first | rw [Function.update_of_ne (by omega)])
  have hag30 : AgreeOn (hp0 + 30) (c.data.regs regHp) c.data.mem c'.data.mem := fun x hx1 _ => hnot_link x fun k => by omega
  have hlift : ∀ (s : Nat) {t : Ty (atomicSig ℓ Pt)} {v : t.denote}, (s % 2 = 0 ∨ s = 21) →
      Repr w (@sEnc (atomicSig ℓ Pt) _) (hp0 + 30) (c.data.regs regHp) c.data.mem t v (c.data.mem (hp0 + s)) →
      Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (hp0 + s)) := fun s _ _ hs hR => by
    rw [hH_eq, hnot_link (hp0 + s) fun k => by omega]
    exact Repr_mono_hb (S := atomicSig ℓ Pt) (by omega) _ _ _ (Repr_stable w (@sEnc (atomicSig ℓ Pt) _) hag30 _ _ _ hR)
  have mkS : ∀ (s : Nat) {t u : Ty (atomicSig ℓ Pt)} {va : t.denote} {vb : u.denote}, s ≤ 18 →
      c'.data.mem (hp0 + (s + 1)) = hp0 + (s + 2) →
      Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base (c'.data.regs regHp) c'.data.mem t va (c'.data.mem (hp0 + s)) →
      Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base (c'.data.regs regHp) c'.data.mem u vb (hp0 + (s + 2)) →
      Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base (c'.data.regs regHp) c'.data.mem (.prod t u) (va, vb) (hp0 + s) :=
    fun s _ _ _ _ hs hlnk ha hb' => ⟨by omega, by omega, by rw [hH_eq]; omega, ha, by rw [Nat.add_assoc, hlnk]; exact hb'⟩
  obtain ⟨r0, r2, r4, r6, r8, r10, r12, r14, r16, r18, r20, r21⟩ := hAllR
  refine ⟨by simp [c', splitFinCode, wireLinkStepCode, hq0'], by gsimp [c', splitFinCode, wireLinkStepCode, List.cons_append, List.nil_append, hFp],
    hH_eq, (hnot_link (fp + dst) fun k => by omega).trans hm_dst, fun x hx hne => (hnot_link x fun k => by omega).trans (hlow x hx hne), ?_⟩
  rw [ghostSplitEval_eq g]
  have p10 : Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base (c'.data.regs regHp) c'.data.mem
      (.prod (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))) (.base (.bytes 32)))
      ((g.session.receiverChains.take 5).map evalRecvChain, g.session.pqRatchetState) (hp0 + 20) :=
    ⟨by omega, by omega, by rw [hH_eq]; omega, hlift 20 (by omega) r20, by rw [show (hp0 + 20) + 1 = hp0 + 21 by omega]; exact hlift 21 (by omega) r21⟩
  have p9 := mkS 18 (by decide) (by rw [hm_eq]; upd_ne) (hlift 18 (by omega) r18) p10
  have p8 := mkS 16 (by decide) (by rw [hm_eq]; upd_ne) (hlift 16 (by omega) r16) p9
  have p7 := mkS 14 (by decide) (by rw [hm_eq]; upd_ne) (hlift 14 (by omega) r14) p8
  have p6 := mkS 12 (by decide) (by rw [hm_eq]; upd_ne) (hlift 12 (by omega) r12) p7
  have p5 := mkS 10 (by decide) (by rw [hm_eq]; upd_ne) (hlift 10 (by omega) r10) p6
  have p4 := mkS 8 (by decide) (by rw [hm_eq]; upd_ne) (hlift 8 (by omega) r8) p5
  have p3 := mkS 6 (by decide) (by rw [hm_eq]; upd_ne) (hlift 6 (by omega) r6) p4
  have p2 := mkS 4 (by decide) (by rw [hm_eq]; upd_ne) (hlift 4 (by omega) r4) p3
  have p1 := mkS 2 (by decide) (by rw [hm_eq]; upd_ne) (hlift 2 (by omega) r2) p2
  have hlink0 : c'.data.mem (hp0 + 1) = hp0 + 2 := by rw [hm_eq]; upd_ne
  exact ⟨by omega, hhb_hp0, by rw [hH_eq]; omega, by simpa using hlift 0 (by omega) r0, by rw [hlink0]; exact p1⟩

/-- Full finisher for `.ghostStateSplit` (`2,214` instructions, `0` wide bits). -/
@[expose] def ghostStateSplitFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  splitSetupCode w dst ++ readBitToSpineCode dst 0 ++ readRawToSpineCode 5 dst 2 (oF + 50) ++
  readRawToSpineCode 8 dst 4 (oF + 114) ++ readRemIdStageCode dst (oF + 178) ++
  readRawToSpineCode 8 dst 8 (oF + 272) ++ readRawToSpineCode 5 dst 10 (oF + 336) ++
  readScStageCode dst (oF + 400) ++ readRcsStageCode dst (oF + 722) ++
  readBitToSpineCode dst 12 ++ readPqStStageCode dst (oF + 1688) ++
  readEpStageCode dst (oF + 1817) ++ readCEpsStageCode dst (oF + 1932) ++ splitFinCode dst

@[simp] theorem ghostStateSplitFin_length (w dst oF : Nat) : (ghostStateSplitFin w dst oF).length = 2214 := by simp [ghostStateSplitFin]

private theorem prefix_seg_getElem (bs_all pre seg suf : List Bool) (heq : bs_all = pre ++ seg ++ suf) {t : Nat} (ht : t < seg.length) :
    bs_all[pre.length + t]'(by rw [heq]; simp; omega) = seg[t]'ht := by
  have hg : bs_all[pre.length + t]'(by rw [heq]; simp; omega) = (pre ++ seg ++ suf)[pre.length + t]'(by simp; omega) := by congr 1
  rw [hg, List.getElem_append_left (by simp; omega), List.getElem_append_right (Nat.le_add_right _ _)]; simp

set_option linter.unusedSimpArgs false in
theorem ghostStateSplitFin_det {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (g : GhostState (List (BitVec 8))) (hb_base dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hb : BlockAt p oF (ghostStateSplitFin w dst oF)) :
    ∃ gF, DetB (spec := spec) w M p oF 2214
      (fun c => (0 < hb_base ∧ c.data.regs regFp + dst + room ≤ hb_base ∧ hb_base ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + ghostSplitExtra g)) ∧
        ValFitsW w (@sEnc (atomicSig ℓ Pt) _) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval (ℓ := ℓ) (Pt := Pt) g) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base (c.data.regs regHp) c.data.mem (GhostStT (ℓ := ℓ) (Pt := Pt)) g (c.data.mem (c.data.regs regFp + (dst + 1))))
      gF
      (fun c c' => c'.queries = c.queries ∧ FinPost w (@sEnc (atomicSig ℓ Pt) _) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) hb_base dst
        (ghostSplitExtra g) ((atomicPureOps ℓ Pt).eval .ghostStateSplit g) c c') (ghostSplitExtra g) := by
  have hb14 : BlockAt p (oF + 2179) (splitFinCode dst) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.right
  have hb13 : BlockAt p (oF + 1932) (readCEpsStageCode dst (oF + 1932)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.right
  have hb12 : BlockAt p (oF + 1817) (readEpStageCode dst (oF + 1817)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.right
  have hb11 : BlockAt p (oF + 1688) (readPqStStageCode dst (oF + 1688)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.right
  have hb10 : BlockAt p (oF + 1658) (readBitToSpineCode dst 12) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.right
  have hb9 : BlockAt p (oF + 722) (readRcsStageCode dst (oF + 722)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.right
  have hb8 : BlockAt p (oF + 400) (readScStageCode dst (oF + 400)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.left.right
  have hb7 : BlockAt p (oF + 336) (readRawToSpineCode 5 dst 10 (oF + 336)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.right
  have hb6 : BlockAt p (oF + 272) (readRawToSpineCode 8 dst 8 (oF + 272)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.right
  have hb5 : BlockAt p (oF + 178) (readRemIdStageCode dst (oF + 178)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.left.right
  have hb4 : BlockAt p (oF + 114) (readRawToSpineCode 8 dst 4 (oF + 114)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.left.left.right
  have hb3 : BlockAt p (oF + 50) (readRawToSpineCode 5 dst 2 (oF + 50)) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.left.left.left.right
  have hb2 : BlockAt p (oF + 20) (readBitToSpineCode dst 0) := by simpa [ghostStateSplitFin, Nat.add_assoc] using hb.left.left.left.left.left.left.left.left.left.left.left.left.right
  have hb1 : BlockAt p oF (splitSetupCode w dst) := hb.left.left.left.left.left.left.left.left.left.left.left.left.left
  refine det_param _ (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem))
    (fun ⟨q0, fp, hp0, m0⟩ c => ((0 < hb_base ∧ fp + dst + room ≤ hb_base ∧ hb_base ≤ hp0 ∧ Fits w (hp0 + ghostSplitExtra g)) ∧
        ValFitsW w (@sEnc (atomicSig ℓ Pt) _) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval (ℓ := ℓ) (Pt := Pt) g) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base hp0 m0 (GhostStT (ℓ := ℓ) (Pt := Pt)) g (m0 (fp + (dst + 1)))) ∧
      c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp0 ∧ c.data.mem = m0) _
    (fun c h => ⟨h, rfl, rfl, rfl, rfl⟩) (fun ⟨q0, fp, hp0, m0⟩ => ?_)
  by_cases hV : (0 < hb_base ∧ fp + dst + room ≤ hb_base ∧ hb_base ≤ hp0 ∧ Fits w (hp0 + ghostSplitExtra g)) ∧
      ValFitsW w (@sEnc (atomicSig ℓ Pt) _) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval (ℓ := ℓ) (Pt := Pt) g) ∧
      Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base hp0 m0 (GhostStT (ℓ := ℓ) (Pt := Pt)) g (m0 (fp + (dst + 1)))
  swap; · exact det_vac_of fun _ hc => hV hc.1
  obtain ⟨⟨hhb0, hwin, hbh, hfit⟩, hVF, ⟨_, hfL, hblob_g⟩⟩ := hV
  obtain ⟨hf_ep, hf_cel, hf_ce, hf_rc_mks, hf_pq_enc⟩ := valFitsW_ghostSplitEval hVF
  set st := g.session; set bs_all := BitCodec.encode g; set g_ptr := m0 (fp + (dst + 1)); set a := g_ptr + 1
  change Fits w bs_all.length at hfL; change BlobAt w m0 hb_base hp0 g_ptr bs_all at hblob_g
  have hd_fp : Fits w (fp + dst) := fits_mono hfit (by unfold ghostSplitExtra; dsimp only; omega)
  have hfh0 : Fits w (hp0 + 30) := fits_mono hfit (by unfold ghostSplitExtra; dsimp only; omega)
  let s1 : List Bool := [partyToBool g.party]; let s2 := BitCodec.encode st.sessionVersion
  let s3 := BitCodec.encode st.localIdentity; let s4 := BitCodec.encode st.remoteIdentity
  let s5 := BitCodec.encode st.rootKey; let s6 := BitCodec.encode st.previousCounter
  let s7 := BitCodec.encode st.senderChain; let s8 := BitCodec.encode st.receiverChains
  let s9 : List Bool := [st.pendingPreKey]; let s10 := BitCodec.encode st.pqRatchetState
  let s11 := BitCodec.encode g.epoch; let s12 := BitCodec.encode g.chainEpochs
  have hbs_decomp : bs_all = s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8 ++ s9 ++ s10 ++ s11 ++ s12 := by
    have hs8 : s8 = ((st.receiverChains.take 5).flatMap fun rc => true :: BitCodec.encode rc) ++ ((st.receiverChains.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++ [false] := by
      dsimp only [s8]; rw [encodeList_eq_flatMap st.receiverChains]; conv_lhs => rw [← List.take_append_drop 5 st.receiverChains, List.flatMap_append]
    have hs12 : s12 = (g.chainEpochs.flatMap fun e => true :: BitCodec.encode e) ++ [false] := encodeList_eq_flatMap g.chainEpochs
    dsimp only [bs_all, s1, s2, s3, s4, s5, s6, s7, s9, s10, s11]; rw [encode_ghostState_eq g, ← hs8, ← hs12]
  let p0 : List Bool := []; let p1 := p0 ++ s1; let p2 := p1 ++ s2; let p3 := p2 ++ s3; let p4 := p3 ++ s4
  let p5 := p4 ++ s5; let p6 := p5 ++ s6; let p7 := p6 ++ s7; let p8 := p7 ++ s8; let p9 := p8 ++ s9
  let p10 := p9 ++ s10; let p11 := p10 ++ s11; let p12 := p11 ++ s12
  have hp12_eq : bs_all = p12 := by simpa only [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0, List.nil_append, List.append_assoc] using hbs_decomp
  have hlen_s2 : s2.length = 32 := encode_bv_length _; have hlen_s3 : s3.length = 256 := encode_identityKey_len _
  have hlen_s5 : s5.length = 256 := encode_bv_length _; have hlen_s6 : s6.length = 32 := encode_bv_length _
  have hwf32 := wordsFor_32_le hw; have hwf256 := wordsFor_256_le hw
  have hwf_pq : wordsFor w s10.length ≤ 9 * st.pqRatchetState.length + 1 := by
    have : s10.length = 9 * st.pqRatchetState.length + 1 := encode_bytes_len _
    have := wordsFor_le_self (w := w) (L := s10.length) (by omega); omega
  have hrc_sum_le := rcWords_sum_le_extra hw (st.receiverChains.take 5); have hce_words_le := cEps_words_le_extra g.chainEpochs
  let hL0 := hp0 + 30; let hL2 := hL0 + (1 + wordsFor w 32); let hL3 := hL2 + (1 + wordsFor w 256); let hL4 := hL3 + 18
  let hL5 := hL4 + (1 + wordsFor w 256); let hL6 := hL5 + (1 + wordsFor w 32); let hL7 := hL6 + 61
  let hL8 := hL7 + (2 + ((st.receiverChains.take 5).map (rcWords w)).sum)
  let hL10 := hL8 + (1 + wordsFor w s10.length); let hL12 := hL10 + (2 + 2 * g.chainEpochs.length)
  have hL12_bound : hL12 + 62 ≤ hp0 + ghostSplitExtra g := by
    dsimp only [hL12, hL10, hL8, hL7, hL6, hL5, hL4, hL3, hL2, hL0]; unfold ghostSplitExtra; dsimp only [st] at hwf_pq hrc_sum_le ⊢; omega
  let Pre0 : RAMCfg numRegs → Prop := fun c =>
    ((0 < hb_base ∧ fp + dst + room ≤ hb_base ∧ hb_base ≤ hp0 ∧ Fits w (hp0 + ghostSplitExtra g)) ∧
      ValFitsW w (@sEnc (atomicSig ℓ Pt) _) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval (ℓ := ℓ) (Pt := Pt) g) ∧
      Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base hp0 m0 (GhostStT (ℓ := ℓ) (Pt := Pt)) g g_ptr) ∧
    c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp0 ∧ c.data.mem = m0
  have hSet : DetB (spec := spec) w M p oF 20 Pre0 (execs (splitSetupCode w dst)) (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all p0.length c' ∧ c'.data.regs regHp ≤ hL0) 20 :=
    (splitSetup_det (spec := spec) (M := M) oF w dst hb1 fp hp0 hb_base g_ptr m0 q0 bs_all hw rfl (by omega) hblob_g rfl hfh0).mono'
      (fun _ h => h.2) (fun _ _ _ ⟨hR, hH, _⟩ => ⟨hR, le_of_eq hH⟩) le_rfl
  obtain ⟨_, hgS1⟩ := readBoolStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 20) dst 0 hb2 fp hp0 a p0.length (partyToBool g.party) m0 q0 bs_all hw (by omega)
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0, s1])
    (prefix_seg_getElem (t := 0) bs_all p0 s1 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]; rfl) (by simp [s1])) hfL hfh0
  obtain ⟨_, hgS2⟩ := readRawStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 50) 5 dst 2 4 hL0 .u32 st.sessionVersion hb3 fp hp0 a p1.length m0 q0 bs_all s2 hw
    (by omega) (by omega) (by decide) (by omega) rfl hlen_s2 (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, hlen_s2])
    (fun t ht => (prefix_seg_getElem bs_all p1 s2 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2]; rfl) (by rw [hlen_s2]; omega)).symm)
    hfL (fits_mono hfit (by simp only [Nat.reduceMul]; dsimp only [hL0] at hL12_bound ⊢; omega))
  obtain ⟨_, hgS3⟩ := readRawStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 114) 8 dst 4 32 hL2 .idKey st.localIdentity hb4 fp hp0 a p2.length m0 q0 bs_all s3 hw
    (by omega) le_rfl (by decide) (by omega) rfl hlen_s3 (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, hlen_s3])
    (fun t ht => (prefix_seg_getElem bs_all p2 s3 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3]; rfl) (by rw [hlen_s3]; omega)).symm)
    hfL (fits_mono hfit (by simp only [Nat.reduceMul]; omega))
  obtain ⟨_, hgS4⟩ := readRemIdStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 178) dst hL3 hb5 fp hp0 a p3.length st.remoteIdentity m0 q0 bs_all hw
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, s4])
    (fun t ht => prefix_seg_getElem bs_all p3 s4 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, p4]; rfl) ht) hfL (fits_mono hfit (by omega))
  obtain ⟨_, hgS5⟩ := readRawStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 272) 8 dst 8 32 hL4 .bv256 st.rootKey hb6 fp hp0 a p4.length m0 q0 bs_all s5 hw
    (by omega) le_rfl (by decide) (by omega) rfl hlen_s5 (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5, hlen_s5])
    (fun t ht => (prefix_seg_getElem bs_all p4 s5 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, p5]; rfl) (by rw [hlen_s5]; omega)).symm)
    hfL (fits_mono hfit (by simp only [Nat.reduceMul]; omega))
  obtain ⟨_, hgS6⟩ := readRawStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 336) 5 dst 10 4 hL5 .u32 st.previousCounter hb7 fp hp0 a p5.length m0 q0 bs_all s6 hw
    (by omega) (by omega) (by decide) (by omega) rfl hlen_s6 (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6, hlen_s6])
    (fun t ht => (prefix_seg_getElem bs_all p5 s6 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, p6]; rfl) (by rw [hlen_s6]; omega)).symm)
    hfL (fits_mono hfit (by simp only [Nat.reduceMul]; omega))
  obtain ⟨_, hgS7⟩ := readScStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 400) dst hL6 hb8 fp hp0 a p6.length st.senderChain m0 q0 bs_all hw
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7, s7])
    (fun t ht => prefix_seg_getElem bs_all p6 s7 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, p7]; rfl) ht) hfL (fits_mono hfit (by omega))
  obtain ⟨_, hgS8⟩ := readRcsStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 722) dst hL7 hb9 fp hp0 a p7.length st.receiverChains m0 q0 bs_all hw hf_rc_mks
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8, s8])
    (fun t ht => prefix_seg_getElem bs_all p7 s8 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9, p8]; rfl) ht) hfL (fits_mono hfit (by omega))
  obtain ⟨_, hgS9⟩ := readBoolStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 1658) dst 12 hb10 fp hp0 a p8.length st.pendingPreKey m0 q0 bs_all hw (by omega)
    (by rw [hp12_eq]; simp [p12, p11, p10, p9, s9])
    (prefix_seg_getElem (t := 0) bs_all p8 s9 _ (by rw [hp12_eq]; simp [p12, p11, p10, p9]; rfl) (by simp [s9])) hfL hfh0
  obtain ⟨_, hgS10⟩ := readPqStStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 1688) dst hL8 hb11 fp hp0 a p9.length st.pqRatchetState m0 q0 bs_all hw
    (by rw [hp12_eq]; simp [p12, p11, p10, s10])
    (fun t ht => prefix_seg_getElem bs_all p9 s10 _ (by rw [hp12_eq]; simp [p12, p11, p10]; rfl) ht) hfL hf_pq_enc
    (fits_mono hfit (by change hL8 + 1 + wordsFor w s10.length + 1 ≤ hp0 + ghostSplitExtra g; omega))
  obtain ⟨_, hgS11⟩ := readEpStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 1817) dst hb12 fp hp0 a p10.length g.epoch m0 q0 bs_all hw hf_ep
    (by rw [hp12_eq]; simp [p12, p11, s11]) (fun t ht => prefix_seg_getElem bs_all p10 s11 s12 hp12_eq ht) hfL hfh0
  obtain ⟨_, hgS12⟩ := readCEpsStage_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 1932) dst hL10 hb13 fp hp0 a p11.length g.chainEpochs m0 q0 bs_all hw hf_cel hf_ce
    (by rw [hp12_eq]; simp [p12, s12]) (fun t ht => prefix_seg_getElem bs_all p11 s12 [] (by rw [hp12_eq]; simp [p12]) ht) hfL (fits_mono hfit (by omega))
  have hSFin := splitFin_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (oF + 2179) dst hb_base hb14 fp hp0 a p12.length g m0 q0 bs_all hw hhb0 hbh hd_fp hfh0
  let enc := @sEnc (atomicSig ℓ Pt) _
  have pres_true : ∀ slot h h' (m m' : Nat → Nat), hp0 + 30 ≤ h → h ≤ h' → StageMod hp0 slot h m m' → True → True := fun _ _ _ _ _ _ _ _ _ => trivial
  have pres_and : ∀ {slot s : Nat} {P : Nat → (Nat → Nat) → Prop} {ty : Ty (atomicSig ℓ Pt)} {val : ty.denote},
      (∀ h h' (m m' : Nat → Nat), hp0 + 30 ≤ h → h ≤ h' → StageMod hp0 slot h m m' → P h m → P h' m') →
      (hslot : slot < 22 := by decide) → (hs : s < 22 := by decide) → (hne : s ≠ slot := by decide) →
      ∀ h h' (m m' : Nat → Nat), hp0 + 30 ≤ h → h ≤ h' → StageMod hp0 slot h m m' →
        P h m ∧ Repr w enc (hp0 + 30) h m ty val (m (hp0 + s)) → P h' m' ∧ Repr w enc (hp0 + 30) h' m' ty val (m' (hp0 + s)) :=
    fun hP hslot hs hne h h' m m' hge hle hmod ⟨hp, hR⟩ => ⟨hP h h' m m' hge hle hmod hp, stageMod_repr hmod hge hle hslot hs hne hR⟩
  have step_lim : ∀ {l1 l2 l12 S1 S2' S2 lim1 d2 lim2 slot t1 t2 : Nat} {P : Nat → (Nat → Nat) → Prop} {ty : Ty (atomicSig ℓ Pt)} {val : ty.denote} {gb},
      (∃ ga, DetB (spec := spec) w M p oF l1 Pre0 ga (fun _ c => ReadSt w dst fp hp0 a m0 q0 bs_all S1 c ∧ c.data.regs regHp ≤ lim1 ∧ P (c.data.regs regHp) c.data.mem) t1) →
      DetB (spec := spec) w M p (oF + l1) l2 (fun c => ReadSt w dst fp hp0 a m0 q0 bs_all S1 c ∧ c.data.regs regHp ≤ lim1) gb
        (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S2' c' ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + d2 ∧
          Repr w enc (hp0 + 30) (c'.data.regs regHp) c'.data.mem ty val (c'.data.mem (hp0 + slot)) ∧ StageMod hp0 slot (c.data.regs regHp) c.data.mem c'.data.mem) t2 →
      S2' = S2 → l1 + l2 = l12 → lim1 + d2 ≤ lim2 →
      (∀ h h' (m m' : Nat → Nat), hp0 + 30 ≤ h → h ≤ h' → StageMod hp0 slot h m m' → P h m → P h' m') →
      ∃ g12, DetB (spec := spec) w M p oF l12 Pre0 g12 (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all S2 c' ∧ c'.data.regs regHp ≤ lim2 ∧
        (P (c'.data.regs regHp) c'.data.mem ∧ Repr w enc (hp0 + 30) (c'.data.regs regHp) c'.data.mem ty val (c'.data.mem (hp0 + slot)))) (t1 + t2) :=
    fun ⟨_, hga⟩ hgb hS hl hlim hP => ⟨_, (DetB.len_eq (det_seq hga hgb (fun _ _ _ ⟨hR, hle, _⟩ => ⟨hR, hle⟩)) hl).mono' (fun _ h => h)
      (fun _ _ _ ⟨⟨hR1, hle1, hp1⟩, ⟨hR2, hge2, hle2, hRepr2, hmod2⟩⟩ => ⟨hS ▸ hR2, by omega, ⟨hP _ _ _ _ hR1.hp hge2 hmod2 hp1, hRepr2⟩⟩) le_rfl⟩
  have step_fix : ∀ {l1 l2 l12 S1 S2' S2 lim1 slot t1 t2 : Nat} {P : Nat → (Nat → Nat) → Prop} {ty : Ty (atomicSig ℓ Pt)} {val : ty.denote} {gb},
      (∃ ga, DetB (spec := spec) w M p oF l1 Pre0 ga (fun _ c => ReadSt w dst fp hp0 a m0 q0 bs_all S1 c ∧ c.data.regs regHp ≤ lim1 ∧ P (c.data.regs regHp) c.data.mem) t1) →
      DetB (spec := spec) w M p (oF + l1) l2 (ReadSt w dst fp hp0 a m0 q0 bs_all S1) gb
        (fun c c' => ReadSt w dst fp hp0 a m0 q0 bs_all S2' c' ∧ c'.data.regs regHp = c.data.regs regHp ∧
          Repr w enc (hp0 + 30) (c'.data.regs regHp) c'.data.mem ty val (c'.data.mem (hp0 + slot)) ∧ StageMod hp0 slot (c.data.regs regHp) c.data.mem c'.data.mem) t2 →
      S2' = S2 → l1 + l2 = l12 →
      (∀ h h' (m m' : Nat → Nat), hp0 + 30 ≤ h → h ≤ h' → StageMod hp0 slot h m m' → P h m → P h' m') →
      ∃ g12, DetB (spec := spec) w M p oF l12 Pre0 g12 (fun _ c' => ReadSt w dst fp hp0 a m0 q0 bs_all S2 c' ∧ c'.data.regs regHp ≤ lim1 ∧
        (P (c'.data.regs regHp) c'.data.mem ∧ Repr w enc (hp0 + 30) (c'.data.regs regHp) c'.data.mem ty val (c'.data.mem (hp0 + slot)))) (t1 + t2) :=
    fun ⟨_, hga⟩ hgb hS hl hP => ⟨_, (DetB.len_eq (det_seq hga hgb (fun _ _ _ ⟨hR, _, _⟩ => hR)) hl).mono' (fun _ h => h)
      (fun _ _ _ ⟨⟨hR1, hle1, hp1⟩, ⟨hR2, heq2, hRepr2, hmod2⟩⟩ => ⟨hS ▸ hR2, heq2.symm ▸ hle1, ⟨hP _ _ _ _ hR1.hp (by omega) hmod2 hp1, hRepr2⟩⟩) le_rfl⟩
  have c0 : ∃ g0, DetB (spec := spec) w M p oF 20 Pre0 g0 (fun _ c => ReadSt w dst fp hp0 a m0 q0 bs_all p0.length c ∧ c.data.regs regHp ≤ hL0 ∧ True) 20 :=
    ⟨_, hSet.mono' (fun _ h => h) (fun _ _ _ ⟨hR, hle⟩ => ⟨hR, hle, trivial⟩) le_rfl⟩
  have c1 := step_fix (S2 := p1.length) (l12 := 50) c0 hgS1 (by simp [p1, s1]) (by decide) (pres_true 0)
  have c2 := step_lim (S2 := p2.length) (l12 := 114) (lim2 := hL2) c1 hgS2 (by simp [p2, hlen_s2]) (by decide) (by dsimp only [hL2]; simp only [Nat.reduceMul]; omega) (pres_and (pres_true 2))
  have c3 := step_lim (S2 := p3.length) (l12 := 178) (lim2 := hL3) c2 hgS3 (by simp [p3, hlen_s3]) (by decide) (by dsimp only [hL3]; simp only [Nat.reduceMul]; omega) (pres_and (pres_and (pres_true 4)))
  have c4 := step_lim (S2 := p4.length) (l12 := 272) (lim2 := hL4) c3 hgS4 (by simp [p4, s4]) (by decide) (by dsimp only [hL4]; omega) (pres_and (pres_and (pres_and (pres_true 6))))
  have c5 := step_lim (S2 := p5.length) (l12 := 336) (lim2 := hL5) c4 hgS5 (by simp [p5, hlen_s5]) (by decide) (by dsimp only [hL5]; simp only [Nat.reduceMul]; omega) (pres_and (pres_and (pres_and (pres_and (pres_true 8)))))
  have c6 := step_lim (S2 := p6.length) (l12 := 400) (lim2 := hL6) c5 hgS6 (by simp [p6, hlen_s6]) (by decide) (by dsimp only [hL6]; simp only [Nat.reduceMul]; omega) (pres_and (pres_and (pres_and (pres_and (pres_and (pres_true 10))))))
  have c7 := step_lim (S2 := p7.length) (l12 := 722) (lim2 := hL7) c6 hgS7 (by simp [p7, s7]) (by decide) (by dsimp only [hL7]; omega) (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_true 18)))))))
  have c8 := step_lim (S2 := p8.length) (l12 := 1658) (lim2 := hL8) c7 hgS8 (by simp [p8, s8]) (by decide) (by dsimp only [hL8]; omega) (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_true 20))))))))
  have c9 := step_fix (S2 := p9.length) (l12 := 1688) c8 hgS9 (by simp [p9, s9]) (by decide) (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_true 12)))))))))
  have c10 := step_lim (S2 := p10.length) (l12 := 1817) (lim2 := hL10) c9 hgS10 (by simp [p10, s10]) (by decide) (by dsimp only [hL10, s10]; omega) (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_true 21))))))))))
  have c11 := step_fix (S2 := p11.length) (l12 := 1932) c10 hgS11 (by simp [p11, s11]) (by decide) (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_true 14)))))))))))
  obtain ⟨_, hc12⟩ := step_lim (S2 := p12.length) (l12 := 2179) (lim2 := hL12) c11 hgS12 (by simp [p12, s12]) (by decide) (by dsimp only [hL12]; omega) (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_and (pres_true 16))))))))))))
  have hAll := DetB.len_eq (len' := 2214) (det_seq hc12 hSFin
    (fun _ _ _ ⟨hR, _, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, r0⟩, r2⟩, r4⟩, r6⟩, r8⟩, r10⟩, r18⟩, r20⟩, r12⟩, r21⟩, r14⟩, r16⟩⟩ =>
      ⟨hR, r0, r2, r4, r6, r8, r10, r12, r14, r16, r18, r20, r21⟩)) (by decide)
  refine ⟨_, hAll.mono' (fun _ h => h) (fun c _ ⟨_, hq0', hfp', hhp', hm0'⟩ ⟨⟨hR12, hle12, _⟩, ⟨hqF, hFpF, hHpF, hdstF, hlowF, hReprF⟩⟩ _ => ?_) (by unfold ghostSplitExtra; dsimp only [st]; omega)⟩
  have hge30 : hp0 + 30 ≤ _ := hHpF.symm ▸ hR12.hp
  have hle_fin : _ ≤ hL12 := hHpF.symm ▸ hle12
  exact ⟨hqF.trans hq0'.symm, hFpF.trans hfp'.symm, by rw [hhp']; omega, by rw [hhp']; omega,
    fun x hx hne => (hlowF x (hhp' ▸ hx) (hfp' ▸ hne)).trans (congrFun hm0'.symm x), by rw [hfp', hdstF]; exact hReprF⟩

end SplitFin

/-! ## 10. Modular `SmallP` (`wideSum N = 0`), `GenOK`, and `InlineTbl` -/

section SplitWide

private theorem sp_addOff {N off : Nat} (r tmp : Fin numRegs) (hN : 15 ≤ N) (hoff : off ≤ 30) : SmallP N (addOff30Code r tmp off) := by
  simp only [addOff30Code, SmallP, SmallF, true_and, and_true]; omega
private theorem sp_ld {N dst off : Nat} (d : Fin numRegs) (hN : 15 ≤ N) (hd : dst ≤ N) (hoff : off ≤ 30) : SmallP N (loadHp0OffCode dst d off) := by
  simp only [loadHp0OffCode, smallP_append]; exact ⟨⟨⟨hd, trivial, trivial, trivial⟩, sp_addOff d u4 hN hoff⟩, trivial, trivial⟩
private theorem sp_st {N dst off : Nat} (s : Fin numRegs) (hN : 15 ≤ N) (hd : dst ≤ N) (hoff : off ≤ 30) : SmallP N (storeHp0OffCode dst s off) := by
  simp only [storeHp0OffCode, smallP_append]; exact ⟨⟨⟨hd, trivial, trivial, trivial⟩, sp_addOff u1 u4 hN hoff⟩, trivial, trivial⟩
private theorem sp_ef {N k : Nat} (hN : 15 ≤ N) (hk : k ≤ 9) : SmallP N (emitFieldCode k) := by
  rw [emitFieldCode, smallP_append]; exact ⟨smallP_le15 wrCode hN, by simp only [SmallP, SmallF, and_true]; omega⟩
private theorem sp_loop {N oL oEnd : Nat} {cnd : RAMCond numRegs} {body : List (RAMInstr numRegs)}
    (h1 : oEnd ≤ N) (hB : SmallP N body) (h2 : oL ≤ N) :
    SmallP N (.branch cnd oEnd :: body) ∧ SmallP N [.jump oL] := ⟨⟨h1, hB⟩, h2, trivial⟩
private theorem sp_rb {N shift o : Nat} (hN : 15 ≤ N) (hs : shift ≤ 8) (ho : o + 56 ≤ N) : SmallP N (readRawBlobCode shift o) := by
  have hB : SmallP N rawBodyCode := by
    simp only [rawBodyCode, smallP_append]; exact ⟨⟨⟨smallP_le15 rdCode hN, smallP_le15 mask8Code hN⟩, sp_ef hN (by omega)⟩, smallP_le15 stepS8Code hN⟩
  simp only [readRawBlobCode, readRawSegLoop, smallP_append]
  exact ⟨⟨by simp only [SmallP, SmallF, true_and, and_true]; omega, sp_loop (by omega) hB (by omega)⟩, smallP_le15 _ hN⟩
private theorem sp_rsp {N shift dst slot o : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (hs : shift ≤ 8) (hslot : slot ≤ 30) (ho : o + 64 ≤ N) :
    SmallP N (readRawToSpineCode shift dst slot o) := by
  rw [readRawToSpineCode, smallP_append]; exact ⟨sp_rb hN hs (by omega), sp_st xF hN hd hslot⟩
private theorem sp_scan {N o : Nat} (hN : 15 ≤ N) (ho : o + 48 ≤ N) : SmallP N (scanBytesCode o) := by
  rw [scanBytesCode, skipBytesScanLoop, smallP_append]
  exact ⟨smallP_le15 skipTagCheckCode hN, smallP_while (by omega) (smallP_le15 skipBytesBodyCode hN) (by omega)⟩
private theorem sp_skB {N o : Nat} (hN : 15 ≤ N) (ho : o + 50 ≤ N) : SmallP N (skipBytesTailCode o) := by
  rw [skipBytesTailCode, smallP_append]; exact ⟨sp_scan hN (by omega), smallP_le15 _ hN⟩
private theorem sp_nat {N o : Nat} (hN : 15 ≤ N) (ho : o + 107 ≤ N) : SmallP N (readNatCode o) := by
  simp only [readNatCode, nat4Loop, nat1Loop, smallP_append]
  exact ⟨⟨⟨⟨smallP_le15 natInitCode hN, sp_loop (by omega) (smallP_le15 nat4BodyCode hN) (by omega)⟩, smallP_le15 nat1PrepCode hN⟩,
    sp_loop (by omega) (smallP_le15 nat1BodyCode hN) (by omega)⟩, smallP_le15 _ hN⟩
private theorem sp_ite2 {N oT oEnd : Nat} {cnd : RAMCond numRegs} {armE armT : List (RAMInstr numRegs)}
    (h1 : oT ≤ N) (hE : SmallP N armE) (h2 : oEnd ≤ N) (hT : SmallP N armT) :
    SmallP N (.branch cnd oT :: armE) ∧ SmallP N (.jump oEnd :: armT) := ⟨⟨h1, hE⟩, h2, hT⟩

theorem sp_ghostStateSplitFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst + 2 ≤ N) (ho : oF + 2214 ≤ N) :
    SmallP N (ghostStateSplitFin w dst oF) := by
  have hd0 : dst ≤ N := by omega
  have hSetup : SmallP N (splitSetupCode w dst) := by
    rw [splitSetupCode, smallP_append]; refine ⟨?_, sp_addOff regHp u2 hN le_rfl⟩; simp only [SmallP, SmallF, true_and, and_true]; omega
  have hBit : ∀ s ≤ 30, SmallP N (readBitToSpineCode dst s) := fun s hs => by
    rw [readBitToSpineCode, smallP_append]; exact ⟨smallP_le15 readBitCode hN, sp_st u3 hN hd0 hs⟩
  have hRemId : SmallP N (readRemIdStageCode dst (oF + 178)) := by
    have hArm : SmallP N (remIdSomeBuildCode (oF + 178 + 24)) := by
      rw [remIdSomeBuildCode, smallP_append]; exact ⟨sp_rb hN le_rfl (by omega), smallP_le15 remIdBoxCode hN⟩
    simp only [readRemIdStageCode, smallP_append]
    exact ⟨⟨⟨smallP_le15 readBitCode hN, smallP_le15 _ hN⟩, sp_ite2 (by omega) hArm (by omega) (smallP_le15 _ hN)⟩, sp_st u3 hN hd0 (by omega)⟩
  have hSc : SmallP N (readScStageCode dst (oF + 400)) := by
    have hArm : SmallP N (scSomeBuildCode dst (oF + 400 + 24)) := by
      simp only [scSomeBuildCode, scLoadScratchCode, smallP_append]
      exact ⟨⟨⟨⟨⟨sp_rsp hN hd0 le_rfl (by omega) (by omega), sp_rsp hN hd0 le_rfl (by omega) (by omega)⟩,
        sp_rsp hN hd0 le_rfl (by omega) (by omega)⟩, sp_rb hN (by omega) (by omega)⟩,
        ⟨⟨sp_ld xD hN hd0 (by omega), sp_ld xE hN hd0 (by omega)⟩, sp_ld xP hN hd0 (by omega)⟩⟩, smallP_le15 scAllocCode hN⟩
    simp only [readScStageCode, smallP_append]
    exact ⟨⟨⟨smallP_le15 readBitCode hN, smallP_le15 _ hN⟩, sp_ite2 (by omega) hArm (by omega) (smallP_le15 _ hN)⟩, sp_st u3 hN hd0 (by omega)⟩
  have hCk : ∀ oC, oC + 170 ≤ N → SmallP N (readCkOptCode dst oC) := fun oC hoC => by
    have hArm : SmallP N (ckSomeBuildCode dst (oC + 24)) := by
      simp only [ckSomeBuildCode, smallP_append]
      exact ⟨⟨⟨sp_rsp hN hd0 le_rfl (by omega) (by omega), sp_rb hN (by omega) (by omega)⟩, sp_ld xD hN hd0 (by omega)⟩, smallP_le15 ckAllocCode hN⟩
    simp only [readCkOptCode, smallP_append]
    exact ⟨⟨⟨smallP_le15 readBitCode hN, smallP_le15 _ hN⟩, sp_ite2 (by omega) hArm (by omega) (smallP_le15 _ hN)⟩, sp_st u3 hN hd0 (by omega)⟩
  have hMks : ∀ oM, oM + 325 ≤ N → SmallP N (readMksCode dst oM) := fun oM hoM => by
    have hSeed : SmallP N (readSeedKeyCode (oM + 53 + 1 + 2)) := by
      simp only [readSeedKeyCode, deconvLoop, smallP_append]
      exact ⟨⟨⟨smallP_le15 _ hN, sp_loop (by omega) (smallP_le15 dbodyCode hN) (by omega)⟩, sp_skB hN (by omega)⟩, smallP_le15 _ hN⟩
    have hB : SmallP N (mksBodyCode dst (oM + 53 + 1)) := by
      simp only [mksBodyCode, mksSnocCode, smallP_append]
      exact ⟨⟨⟨⟨⟨smallP_le15 _ hN, hSeed⟩, sp_st xF hN hd0 (by omega)⟩, sp_rb hN (by omega) (by omega)⟩,
        ⟨⟨⟨⟨⟨sp_ld xD hN hd0 (by omega), sp_ld xE hN hd0 (by omega)⟩, sp_ld xP hN hd0 (by omega)⟩, smallP_le15 mksSnocCoreCode hN⟩, sp_st xE hN hd0 (by omega)⟩, sp_st xP hN hd0 (by omega)⟩⟩,
        smallP_le15 skipTagCheckCode hN⟩
    simp only [readMksCode, mksInitCode, mksLoop, mksFinishCode, smallP_append]
    exact ⟨⟨⟨⟨⟨⟨smallP_le15 cEpsAllocHdrCode hN, sp_st u3 hN hd0 (by omega)⟩, sp_st xE hN hd0 (by omega)⟩, sp_st xD hN hd0 (by omega)⟩, smallP_le15 skipTagCheckCode hN⟩,
      sp_loop (by omega) hB (by omega)⟩,
      ⟨⟨⟨smallP_le15 _ hN, sp_ld xD hN hd0 (by omega)⟩, sp_ld xE hN hd0 (by omega)⟩, smallP_le15 _ hN⟩⟩
  have hRcs : SmallP N (readRcsStageCode dst (oF + 722)) := by
    have hChk : SmallP N (rcCheckCode dst) := by
      simp only [rcCheckCode, smallP_append]; exact ⟨⟨smallP_le15 skipTagCheckCode hN, sp_ld xD hN hd0 (by omega)⟩, smallP_le15 rcCheckTailCode hN⟩
    have hSMk : ∀ oM, oM + 104 ≤ N → SmallP N (skipMksCode oM) := fun oM hoM => by
      have hBMk : SmallP N (skipMkBodyCode (oM + 22 + 1)) := by
        simp only [skipMkBodyCode, smallP_append]
        exact ⟨⟨⟨smallP_le15 _ hN, sp_skB hN (by omega)⟩, smallP_le15 skipMkCtrCode hN⟩, smallP_le15 skipTagCheckCode hN⟩
      simp only [skipMksCode, skipMkLoop, smallP_append]
      exact ⟨⟨smallP_le15 skipTagCheckCode hN, sp_loop (by omega) hBMk (by omega)⟩, smallP_le15 _ hN⟩
    have hBRc : SmallP N (rcBodyCode dst (oF + 722 + 65 + 1)) := by
      simp only [rcBodyCode, rcSnocCode, smallP_append]
      exact ⟨⟨⟨⟨⟨smallP_le15 _ hN, sp_rsp hN hd0 le_rfl (by omega) (by omega)⟩, hCk _ (by omega)⟩, hMks _ (by omega)⟩,
        ⟨⟨⟨⟨⟨⟨⟨sp_ld xD hN hd0 (by omega), sp_ld xE hN hd0 (by omega)⟩, sp_ld xP hN hd0 (by omega)⟩, sp_ld xF hN hd0 (by omega)⟩, sp_ld u5 hN hd0 (by omega)⟩, smallP_le15 rcSnocCoreCode hN⟩, sp_st xF hN hd0 (by omega)⟩, sp_st u5 hN hd0 (by omega)⟩⟩, hChk⟩
    have hBSk : SmallP N (skipRcBodyCode (oF + 722 + 752 + 22 + 1)) := by
      simp only [skipRcBodyCode, smallP_append]
      exact ⟨⟨⟨⟨smallP_le15 skipRcSrkCode hN, smallP_le15 readBitCode hN⟩, smallP_le15 skipRcCkRestCode hN⟩, hSMk _ (by omega)⟩, smallP_le15 skipTagCheckCode hN⟩
    simp only [readRcsStageCode, readRcsTake5Code, rcInitCode, rcLoop, rcFinishCode, skipRcTailCode, skipRcLoop, smallP_append]
    exact ⟨⟨⟨⟨⟨⟨⟨smallP_le15 cEpsAllocHdrCode hN, sp_st u3 hN hd0 (by omega)⟩, sp_st xE hN hd0 (by omega)⟩, sp_st xD hN hd0 (by omega)⟩, hChk⟩,
      sp_loop (by omega) hBRc (by omega)⟩,
      ⟨⟨sp_ld xD hN hd0 (by omega), sp_ld xE hN hd0 (by omega)⟩, smallP_le15 _ hN⟩⟩,
      ⟨⟨smallP_le15 skipTagCheckCode hN, sp_loop (by omega) hBSk (by omega)⟩, smallP_le15 _ hN⟩⟩
  have hPqSt : SmallP N (readPqStStageCode dst (oF + 1688)) := by
    simp only [readPqStStageCode, readBytesBlobCode, copyLoop, smallP_append]
    exact ⟨⟨⟨⟨⟨⟨smallP_le15 _ hN, sp_scan hN (by omega)⟩, smallP_le15 readBytesPrepCode hN⟩, sp_loop (by omega) (smallP_le15 bodyCode hN) (by omega)⟩,
      smallP_le15 emitFalseCode hN⟩, smallP_le15 readBytesPostCode hN⟩, sp_st xF hN hd0 (by omega)⟩
  have hEp : SmallP N (readEpStageCode dst (oF + 1817)) := by
    rw [readEpStageCode, smallP_append]; exact ⟨sp_nat hN (by omega), sp_st xD hN hd0 (by omega)⟩
  have hCEps : SmallP N (readCEpsStageCode dst (oF + 1932)) := by
    have hBC : SmallP N (cEpsBodyCode dst (oF + 1932 + 53 + 1)) := by
      simp only [cEpsBodyCode, cEpsSnocCode, smallP_append]
      exact ⟨⟨⟨smallP_le15 _ hN, sp_nat hN (by omega)⟩,
        ⟨⟨⟨⟨sp_ld xE hN hd0 (by omega), sp_ld xF hN hd0 (by omega)⟩, smallP_le15 cEpsSnocCoreCode hN⟩, sp_st xE hN hd0 (by omega)⟩, sp_st xF hN hd0 (by omega)⟩⟩, smallP_le15 skipTagCheckCode hN⟩
    simp only [readCEpsStageCode, cEpsInitCode, cEpsLoop, cEpsFinishCode, smallP_append]
    exact ⟨⟨⟨⟨⟨⟨smallP_le15 cEpsAllocHdrCode hN, sp_st u3 hN hd0 (by omega)⟩, sp_st xE hN hd0 (by omega)⟩, sp_st xD hN hd0 (by omega)⟩, smallP_le15 skipTagCheckCode hN⟩,
      sp_loop (by omega) hBC (by omega)⟩,
      ⟨⟨⟨smallP_le15 _ hN, sp_ld xD hN hd0 (by omega)⟩, sp_ld xE hN hd0 (by omega)⟩, smallP_le15 _ hN⟩⟩
  have hW := smallP_le15 wireLinkStepCode hN
  have hFin : SmallP N (splitFinCode dst) := by
    simp only [splitFinCode, smallP_append]; exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by simp only [SmallP, SmallF, true_and, and_true]; omega, hW⟩, hW⟩, hW⟩, hW⟩, hW⟩, hW⟩, hW⟩, hW⟩, hW⟩, hW⟩
  simp only [ghostStateSplitFin, smallP_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSetup, hBit 0 (by omega)⟩, sp_rsp hN hd0 (by omega) (by omega) (by omega)⟩, sp_rsp hN hd0 le_rfl (by omega) (by omega)⟩, hRemId⟩,
    sp_rsp hN hd0 le_rfl (by omega) (by omega)⟩, sp_rsp hN hd0 (by omega) (by omega) (by omega)⟩, hSc⟩, hRcs⟩, hBit 12 (by omega)⟩, hPqSt⟩, hEp⟩, hCEps⟩, hFin⟩

/-- `ghostStateSplitFin` has **zero** wide bits (`wideSum N = 0`). -/
theorem wideSum_ghostStateSplitFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst + 2 ≤ N) (ho : oF + 2214 ≤ N) :
    wideSum N (ghostStateSplitFin w dst oF) = 0 :=
  wideSum_of_smallP hN (sp_ghostStateSplitFin hN hwN hd ho)

theorem finW_ghostStateSplit {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => ghostStateSplitFin w dst oF) 2214 2 0 := fun _ dst oF hd ho =>
  ⟨ghostStateSplitFin_length w dst oF, (wideSum_ghostStateSplitFin hN hwN hd ho).le⟩

end SplitWide

section SplitTable

open Computational.Proofs.WordRAM.Compile.InlineGhostState (ghostStateJoinOp gen_ghostStateJoin genW_ghostStateJoin ghostJoinExtra_le_budget)

variable (ℓ : Nat) (Pt : Type)

@[expose] def codeGhostStateSplit (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => ghostStateSplitFin w dst oF)

theorem genW_ghostStateSplit {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeGhostStateSplit w ga la) (la + 2214) (opReq ra) (La + 0) :=
  genW_un hA (finW_ghostStateSplit hN hwN) le_rfl

theorem gen_ghostStateSplit [BitCodec Pt] {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.ghostStateSplit))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat) (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeGhostStateSplit w ga la) (la + 2214) (opReq ra)
      (fun ρ => Xa ρ + ghostSplitExtra (a.eval ρ)) (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.ghostStateSplit a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeGhostStateSplit, codeUn, List.length_append, hlA, ghostStateSplitFin_length],
    fun ρ => tA ρ + ghostSplitExtra (a.eval ρ), fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeGhostStateSplit, codeUn] at hblk
  have hblkF : BlockAt p (oP + la) (ghostStateSplitFin w dst (oP + la)) :=
    @Eq.subst Nat (fun k => BlockAt p (oP + k) (ghostStateSplitFin w dst (oP + la))) _ _ (hlA offs (dst + 1) oP) hblk.right
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.ghostStateSplit a) a offs dst room oP la 2214 tA
    (fun ρ => ghostSplitExtra (a.eval ρ)) (by omega) (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1)
    (fun ρ hb_base {ι} {spec} _ _ => ?_)
  obtain ⟨g, hg⟩ := ghostStateSplitFin_det (spec := spec) (w := w) (M := M) (p := p) ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by omega) (by omega) hblkF
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, ⟨_, hVF, _⟩, hR⟩ => ⟨⟨hb0, hw', hbh, hfit⟩, hVF, hR⟩) (fun _ _ _ h => h) le_rfl⟩

/-- Inline entry for `.ghostStateSplit`. -/
@[expose] def ghostStateSplitOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .ghostStateSplit where
  code := codeGhostStateSplit w
  len := fun la => la + 2214
  req := opReq
  x := ghostSplitExtra

/-- Standalone inline table for `.ghostStateSplit`. -/
@[expose] def atomicGhostStateSplitTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .ghostStateSplit => some (ghostStateSplitOp ℓ Pt w)
  | _ => none

theorem atomicGhostStateSplitTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicGhostStateSplitTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h; cases o <;> simp only [atomicGhostStateSplitTbl, reduceCtorEq, Option.some.injEq] at h
  case ghostStateSplit => subst h; intro M Γ a ga la ra Xa hA; exact gen_ghostStateSplit ℓ Pt hw a ga la ra Xa hA

theorem atomicGhostStateSplitTbl_covers_ghostStateSplit (w : Nat) :
    (atomicGhostStateSplitTbl ℓ Pt w).Covers AtomicPureOp.ghostStateSplit := by simp [InlineTbl.Covers, atomicGhostStateSplitTbl]

theorem atomicGhostStateSplitTbl_bnd0 (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .ghostStateSplit v ≤ s .ghostStateSplit v) :
    TblBnd (atomicGhostStateSplitTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 2214 N (fun _ => 0) where
  x_le o io h v := by
    cases o <;> simp only [atomicGhostStateSplitTbl, reduceCtorEq, Option.some.injEq] at h
    case ghostStateSplit => subst h; have := ghostSplitExtra_le_budget (ℓ := ℓ) (Pt := Pt) v; have := hs v; show ghostSplitExtra v ≤ _; omega
  req_le o io h ra := by
    cases o <;> simp only [atomicGhostStateSplitTbl, reduceCtorEq, Option.some.injEq] at h
    case ghostStateSplit => subst h; show max 2 (ra + 1) ≤ ra + 7; omega
  len_le o io h la := by
    cases o <;> simp only [atomicGhostStateSplitTbl, reduceCtorEq, Option.some.injEq] at h
    case ghostStateSplit => subst h; exact le_rfl
  genW o io h ga la ra La hA := by
    cases o <;> simp only [atomicGhostStateSplitTbl, reduceCtorEq, Option.some.injEq] at h
    case ghostStateSplit => subst h; rw [Nat.add_comm]; exact genW_ghostStateSplit hN hwN ga la ra La hA

theorem atomicGhostStateSplitTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .ghostStateSplit v ≤ s .ghostStateSplit v) :
    TblBnd (atomicGhostStateSplitTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 2214 N (fun _ => 88) :=
  (atomicGhostStateSplitTbl_bnd0 ℓ Pt w hN hwN s hs).mono (fun _ _ => le_rfl) le_rfl le_rfl (fun _ => Nat.zero_le _)

/-- Combined `GhostState` inline table covering BOTH `.ghostStateJoin` and `.ghostStateSplit`. -/
@[expose] def atomicGhostStateFullTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .ghostStateJoin => some (ghostStateJoinOp ℓ Pt w)
  | .ghostStateSplit => some (ghostStateSplitOp ℓ Pt w)
  | _ => none

theorem atomicGhostStateFullTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicGhostStateFullTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h; cases o <;> simp only [atomicGhostStateFullTbl, reduceCtorEq, Option.some.injEq] at h
  case ghostStateJoin => subst h; intro M Γ a ga la ra Xa hA; exact gen_ghostStateJoin ℓ Pt hw a ga la ra Xa hA
  case ghostStateSplit => subst h; intro M Γ a ga la ra Xa hA; exact gen_ghostStateSplit ℓ Pt hw a ga la ra Xa hA

theorem atomicGhostStateFullTbl_covers_ghostStateJoin (w : Nat) :
    (atomicGhostStateFullTbl ℓ Pt w).Covers AtomicPureOp.ghostStateJoin := by simp [InlineTbl.Covers, atomicGhostStateFullTbl]

theorem atomicGhostStateFullTbl_covers_ghostStateSplit (w : Nat) :
    (atomicGhostStateFullTbl ℓ Pt w).Covers AtomicPureOp.ghostStateSplit := by simp [InlineTbl.Covers, atomicGhostStateFullTbl]

theorem atomicGhostStateFullTbl_bnd0 (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hsJ : ∀ v, (atomicPureOps ℓ Pt).ioW .ghostStateJoin v ≤ s .ghostStateJoin v)
    (hsS : ∀ v, (atomicPureOps ℓ Pt).ioW .ghostStateSplit v ≤ s .ghostStateSplit v) :
    TblBnd (atomicGhostStateFullTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 2214 N (fun _ => 0) where
  x_le o io h v := by
    cases o <;> simp only [atomicGhostStateFullTbl, reduceCtorEq, Option.some.injEq] at h
    case ghostStateJoin => subst h; have := ghostJoinExtra_le_budget v; have := hsJ v; show InlineGhostState.ghostJoinExtra v ≤ _; omega
    case ghostStateSplit => subst h; have := ghostSplitExtra_le_budget (ℓ := ℓ) (Pt := Pt) v; have := hsS v; show ghostSplitExtra v ≤ _; omega
  req_le o io h ra := by
    cases o <;> simp only [atomicGhostStateFullTbl, reduceCtorEq, Option.some.injEq] at h
    case ghostStateJoin => subst h; show max 2 (ra + 1) ≤ ra + 7; omega
    case ghostStateSplit => subst h; show max 2 (ra + 1) ≤ ra + 7; omega
  len_le o io h la := by
    cases o <;> simp only [atomicGhostStateFullTbl, reduceCtorEq, Option.some.injEq] at h
    case ghostStateJoin => subst h; show la + 1490 ≤ la + 2214; omega
    case ghostStateSplit => subst h; exact le_rfl
  genW o io h ga la ra La hA := by
    cases o <;> simp only [atomicGhostStateFullTbl, reduceCtorEq, Option.some.injEq] at h
    case ghostStateJoin => subst h; rw [Nat.add_comm]; exact genW_ghostStateJoin hN hwN ga la ra La hA
    case ghostStateSplit => subst h; rw [Nat.add_comm]; exact genW_ghostStateSplit hN hwN ga la ra La hA

theorem atomicGhostStateFullTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hsJ : ∀ v, (atomicPureOps ℓ Pt).ioW .ghostStateJoin v ≤ s .ghostStateJoin v)
    (hsS : ∀ v, (atomicPureOps ℓ Pt).ioW .ghostStateSplit v ≤ s .ghostStateSplit v) :
    TblBnd (atomicGhostStateFullTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 2214 N (fun _ => 88) :=
  (atomicGhostStateFullTbl_bnd0 ℓ Pt w hN hwN s hsJ hsS).mono (fun _ _ => le_rfl) le_rfl le_rfl (fun _ => Nat.zero_le _)

end SplitTable

end Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
