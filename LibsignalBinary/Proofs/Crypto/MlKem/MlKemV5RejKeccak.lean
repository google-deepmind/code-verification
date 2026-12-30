/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine -- proof-setup: allow-public-import
import ProofLib.Arm64.V4.Arm64WpSteps
import ProofLib.Arm64.IPM
import ProofLib.Core.Pure.BitOps.Rotate
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs

/-!
# Unified Rejection-Sampling & Keccak-24 NEON Verifier for ML-KEM V5 (`MlKemV5RejKeccak`)

Parameterized computational-reflection verifiers for ML-KEM-768 (`K = 3`) and ML-KEM-1024
(`K = 4`) KeyGen, Encaps, and Decaps across **both** total (`BufReaches` / `wpBlockTerm`) and
partial/divergence (`jump` / `wpBlockPartial`) modes:

1. **Section 1**: Universal `BufReaches` ↔ `jump` / `wpBlockTerm` / `wpBlockPartial` bridge
   (zero `checkMem2Reg` needed via `checkMem2Reg_empty`) and byte-slice / `BufMem` helpers.
2. **Section 2**: Unified 24-byte (`16` 12-bit candidates, `Q = 3329`) rejection-sampling
   symbolic evaluator, DAG/ladder checker (`checkRejNodes`, `checkRejLadder`, `checkRejLadderWith`),
   split-buffer and flat-stack soundness for `BufReaches`, `jump`, `wpBlockTerm`, and
   `wpBlockPartial`, plus reusable chunk-loop, column-loop, and coinductive divergence refill
   combinators.
3. **Section 3**: Unified 24-round NEON `Keccak-f[1600]` loop verifier (`KeccakLoopCfg`,
   `checkKeccak24`, `checkKeccak24Flat`) building directly on `KeccakNeonPermute` with
   write-before-read (`inLane?` vs `outLane?`) slots and soundness for flat-stack `BufReaches`,
   flat-stack `jump` / `wpBlockTerm` / `wpBlockPartial`, and per-slot `loopSlotsProp`
   `jump` / `wpBlockTerm` / `wpBlockPartial`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak

public section

open Arm64 (leBytes16 leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails emp ptsTo sepConj_assoc sepConj_comm)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine (idxTreeOfList get?_idxTreeOfList NatTrie)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open ProofLib.V4 (
  BlockId AllocaId VarId RawId MemW CorePureOp Op Term V4Block V4Fn Val
  envGet envGetList evalCorePureOp evalBinOp evalCmpPred evalOvfPred bvInsertBits
  wpOps wpTerm wpBlockStep wpBlockTerm wpBlockPartial
  wpBlockTerm_unfold wpBlockPartial_fold wpBlockPartial_loop
)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64CallCfg arm64V4Arch arm64RawTable arm64RawSimdEval SimdRawKey evalSimdThreeSameVal
)
open ProofLib.Core.V5 (
  RegEnv BufCell BufMem BufRawSem BufFuncMReaches BufReaches StepOutcome
  Mem2RegPlan promoteFn promoteBlock promoteOps evalPromotedOps evalPromotedTerm
  evalPromotedBlockStep evalPromotedBlockStep_of_eq interpBufMem updateBytes
  checkMem2Reg_empty mem2reg_blockStep_sound wpFuncM_of_bufFuncMReaches
  absEnvMatches_nil regEnvWf_init
)
open ProofLib.Arm64.V5 (arm64BufRawSem arm64WpSyscall_frame_l)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakF1600 keccakF1600Round keccakRoundConstants
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 pack2x64 lane64_pack2x64
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  parseRej12Triple parseRej12Chunk24 packHalfwordsLE rejWriteCandidates
  parseRej12Chunk24_length_le_16 packHalfwordsLE_length rejWriteCandidates_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  dualLane keccakRcAtom ld1r_2d_pack
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (
  KExpr KVal KParamDesc KExitDesc KeccakLoopSpec
  simKeccakPure simKeccakRaw slotPull slotsProp initSymSlots checkFinalSlots
  evalLoopParams evalLoopExitArgs loopSlotsProp scratchSlot128
  keccakSpecRound eval_keccakSpecRound
  flattenXor insertSorted sortKExprs rebuildXor mkXor mkOr mkUsra
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  simdAdd2d simdShl2d simdUsra2d zipSimdLanes_add_2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  keccakRoundFrom keccakRoundFrom_zero keccakRoundFrom_24 keccakRoundFrom_step
  keccakRcAtom_slice_eq_leBytes64 roData_keccakRc_ptsTo
  bv64_eight_mul_succ bne_0xc0_true_of_lt bne_0xc0_false_23
)

/-! ## 1. Universal `BufReaches` ↔ Total/Partial/Coinductive Bridge & Byte-Slice Helpers -/

theorem updateBytes_len {bs xs : List (BitVec 8)} {off : Nat}
    (h : off + xs.length ≤ bs.length) :
    (updateBytes bs off xs).length = bs.length := by
  simp only [updateBytes, List.length_append, List.length_take, List.length_drop]; omega

theorem updateBytes_drop_take_self {bs xs : List (BitVec 8)} {off : Nat}
    (h : off + xs.length ≤ bs.length) :
    ((updateBytes bs off xs).drop off).take xs.length = xs := by
  have ht : (bs.take off).length = off := by simp [List.length_take]; omega
  have hd : (bs.take off).drop off = [] := List.drop_eq_nil_of_le (by rw [ht])
  rw [updateBytes, List.append_assoc, List.drop_append, ht, Nat.sub_self, List.drop_zero,
    hd, List.nil_append, List.take_append_of_le_length (Nat.le_refl _), List.take_length]

theorem updateBytes_getElem?_outside {bs xs : List (BitVec 8)} {off i : Nat}
    (h : off + xs.length ≤ bs.length) (hout : i < off ∨ off + xs.length ≤ i) :
    (updateBytes bs off xs)[i]? = bs[i]? := by
  have ht : (bs.take off).length = off := by simp [List.length_take]; omega
  unfold updateBytes
  rcases hout with hlt | hge
  · rw [List.getElem?_append_left (by simp [ht]; omega), List.getElem?_append_left (by omega),
        List.getElem?_take_of_lt hlt]
  · rw [List.getElem?_append_right (by simp [ht]; omega), List.getElem?_drop]
    congr 1; simp [ht]; omega

theorem updateBytes_drop_take_disjoint {bs xs : List (BitVec 8)} {off1 off2 len2 : Nat}
    (h1 : off1 + xs.length ≤ bs.length)
    (hdisj : off1 + xs.length ≤ off2 ∨ off2 + len2 ≤ off1) :
    ((updateBytes bs off1 xs).drop off2).take len2 = (bs.drop off2).take len2 := by
  apply List.ext_getElem?; intro k
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · next hk => exact updateBytes_getElem?_outside h1 (by omega)
  · rfl

theorem list_take_drop_eq_of_getElem? {a b : List (BitVec 8)} {off len : Nat}
    (h : ∀ k < len, a[off + k]? = b[off + k]?) :
    (a.drop off).take len = (b.drop off).take len := by
  apply List.ext_getElem?; intro k
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · next hk => exact h k hk
  · rfl

theorem bufMem_replaceAt_singleton {m : BufMem} {i : Nat} (hi : i < m.length) (c : BufCell) :
    m.replaceAt i [c] = m.set i c := by
  induction m generalizing i with
  | nil => simp at hi
  | cons _ _ ih => cases i with | zero => simp | succ j => simp [ih (by simpa using hi)]

theorem list_set_eq_self {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : l.set i a = l := by
  apply List.ext_getElem?; intro j
  by_cases hj : j = i
  · subst hj; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1, h]
  · rw [List.getElem?_set_ne (Ne.symm hj)]

/-- Chaining combinator for `BufReaches`. -/
theorem bufReaches_bind {pfn : ProofLib.Core.V5.PromotedFn}
    {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {raw : BufRawSem} {Stop₁ Stop₂ : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (h1 : BufReaches pfn symAddr ab tls Stop₁ b vs rs m raw)
    (hRet : ∀ vals nrs m₁, Stop₁ (.ret vals nrs) m₁ → Stop₂ (.ret vals nrs) m₁)
    (hJump : ∀ nb nvs nrs m₁, Stop₁ (.jump nb nvs nrs) m₁ →
      BufReaches pfn symAddr ab tls Stop₂ nb nvs nrs m₁ raw) :
    BufReaches pfn symAddr ab tls Stop₂ b vs rs m raw := by
  induction h1 with
  | done b vs rs m hS => exact hJump b vs rs m hS
  | stepMid b vs rs m Mid hBuf hMidRet _ ih =>
    exact BufReaches.stepMid b vs rs m Mid hBuf
      (fun vals nrs m' hM => hRet vals nrs m' (hMidRet vals nrs m' hM)) ih

/-- Monotonicity of `BufReaches` in its stopping predicate. -/
theorem bufReaches_mono {pfn : ProofLib.Core.V5.PromotedFn}
    {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {raw : BufRawSem} {Stop₁ Stop₂ : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (h1 : BufReaches pfn symAddr ab tls Stop₁ b vs rs m raw)
    (hImp : ∀ out m', Stop₁ out m' → Stop₂ out m') :
    BufReaches pfn symAddr ab tls Stop₂ b vs rs m raw :=
  bufReaches_bind h1 (fun _ _ _ h => hImp _ _ h)
    (fun nb nvs nrs m₁ h => BufReaches.done nb nvs nrs m₁ (hImp _ _ h))

/-- `planFieldsRes` for `Mem2RegPlan.empty` is always `emp` for any alloca list. -/
theorem planFieldsRes_empty (allocas : List ProofLib.V4.AllocaSlot)
    (ab : AllocaId → BitVec 64) (regs : RegEnv) :
    ProofLib.Core.V5.planFieldsRes arm64V4Arch.logic allocas Mem2RegPlan.empty ab regs = emp := by
  unfold ProofLib.Core.V5.planFieldsRes ProofLib.Core.V5.allSlotPartitions
  suffices h : ∀ (l : List (ProofLib.V4.AllocaSlot × Nat)),
      l.foldr (fun p acc =>
        arm64V4Arch.logic.sepConj
          (ProofLib.Core.V5.slotFieldsRes arm64V4Arch.logic (ab p.2) regs
            ((ProofLib.Core.V5.buildSlotPartition p.2 p.1.size Mem2RegPlan.empty).getD []))
          acc) emp = emp by
    simpa [List.foldr_map] using h allocas.zipIdx
  intro l
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldr_cons, ih]
    have hPart : (ProofLib.Core.V5.buildSlotPartition hd.2 hd.1.size Mem2RegPlan.empty).getD [] =
        if 0 < hd.1.size then [ProofLib.Core.V5.SlotPiece.pad 0 hd.1.size] else [] := by
      simp [ProofLib.Core.V5.buildSlotPartition, ProofLib.Core.V5.collectSlotPieces,
        ProofLib.Core.V5.sortPiecesByOff, ProofLib.Core.V5.fillGaps, Mem2RegPlan.empty]
    rw [hPart]
    split <;> simp [ProofLib.Core.V5.slotFieldsRes]

/-- Enter a single `wpBlockStep` block without unfolding `wpBlockTerm` or `wpBlockPartial`. -/
theorem wpBlockStep_enter_arm64
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {fn : V4Fn} {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp}
    {blkId : BlockId} {blk : V4Block} {args : List Val} {P : SepProp}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hOps : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost blk.term env')) :
    P ⊢ wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit jump blkId args := by
  unfold wpBlockStep; rw [hBlk]
  change P ⊢ (emp ∗ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
    (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost blk.term env'))
  rw [AtomSep.emp_sepConj]; exact hOps

/-- Universal `BufReaches` → `jump` lift for **any** `V4Fn` and **any** `wpBlockStep`-closed
    `jump : BlockId → List Val → SepProp` (no `checkMem2Reg` or `keptAllocaPlan` required). -/
theorem jump_of_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {jump : BlockId → List Val → SepProp}
    (hStep : ∀ b vs,
      wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit jump b vs ⊢ jump b vs)
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp}
    {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn fn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      Stop b vs [] m arm64BufRawSem)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ jump nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ jump b vs := by
  have hAux : ∀ {b vs rs m},
      BufReaches (promoteFn fn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        Stop b vs rs m arm64BufRawSem →
      ProofLib.Core.V5.RegEnvWf Mem2RegPlan.empty.fields rs →
      (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ jump b vs := by
    intro b vs rs m hR
    induction hR with
    | done b vs rs m hStop => intro _; exact hJump b vs rs m hStop
    | stepMid b vs rs m Mid hBuf hMidRet _ ih =>
      intro hWf
      apply Entails.trans _ (hStep b vs)
      have hBlkSound := mem2reg_blockStep_sound
        (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
        (arm64WpSyscall_frame_l .erased cfg onExit)
        fn Mem2RegPlan.empty (checkMem2Reg_empty fn)
        jump post tailPost b vs rs hWf (absEnvMatches_nil ab _)
      rw [planFieldsRes_empty] at hBlkSound
      have hFunc : (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
          ProofLib.Core.V5.wpFuncM arm64V4Arch envCtx cfg onExit
            (fun out => match out with
              | .jump nb nvs nrs =>
                  arm64V4Arch.logic.sepImp
                    (arm64V4Arch.logic.pure (ProofLib.Core.V5.RegEnvWf Mem2RegPlan.empty.fields nrs ∧
                      ProofLib.Core.V5.AbsEnvMatches ab (ProofLib.Core.V5.entryAbsAt Mem2RegPlan.empty nb).reverse nvs.reverse))
                    (arm64V4Arch.logic.sepImp
                      (ProofLib.Core.V5.planFieldsRes arm64V4Arch.logic fn.allocas Mem2RegPlan.empty ab nrs)
                      (jump nb nvs))
              | .ret vals nrs =>
                  arm64V4Arch.logic.sepImp
                    (ProofLib.Core.V5.planFieldsRes arm64V4Arch.logic fn.allocas Mem2RegPlan.empty ab nrs)
                    (post vals))
            (fun vals => arm64V4Arch.logic.sepForallT fun nrs : RegEnv =>
              arm64V4Arch.logic.sepImp
                (ProofLib.Core.V5.planFieldsRes arm64V4Arch.logic fn.allocas Mem2RegPlan.empty ab nrs)
                (tailPost vals))
            (evalPromotedBlockStep (promoteFn fn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase b vs rs) := by
        exact wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg onExit hBuf fun out m₁ hQ => by
          cases out with
          | ret vals nrs =>
            dsimp only; rw [planFieldsRes_empty]
            ipm enter as [hM, hF]; ipm intro _
            ipm goal apply by hRet vals nrs m₁ (hMidRet vals nrs m₁ hQ); ipm frame!
          | jump nb nvs nrs =>
            dsimp only; rw [planFieldsRes_empty]
            ipm enter as [hM, hF]; ipm intro pure hP; ipm intro _
            ipm goal apply by ih nb nvs nrs m₁ hQ hP.1; ipm frame!
      exact Entails.trans (by
        ipm enter as [hM, hF]; ipm have hW consuming [hM, hF] by hFunc
        dsimp only [arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]; ipm frame!) hBlkSound
  exact hAux hReach (regEnvWf_init Mem2RegPlan.empty)

/-- Total-mode `BufReaches` → `wpBlockTerm` lift for any `V4Fn`. -/
theorem wpBlockTerm_of_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp}
    {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn fn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      Stop b vs [] m arm64BufRawSem)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b vs :=
  jump_of_bufReaches
    (fun b vs => wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b vs)
    hReach hJump hRet

/-- Partial/divergence-mode `BufReaches` → `wpBlockPartial` lift for any `V4Fn`. -/
theorem wpBlockPartial_of_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp}
    {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn fn Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      Stop b vs [] m arm64BufRawSem)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b vs :=
  jump_of_bufReaches
    (fun b vs => wpBlockPartial_fold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b vs)
    hReach hJump hRet

/-! ## 2. Unified Rejection-Sampling Symbolic Evaluator, DAG Checker, & Loop Combinators -/

/-- ML-KEM modulus `q = 3329`. -/
@[expose] def mlkemQ : Nat := 3329

/-- Extract the `c`-th 12-bit candidate (`0 ≤ c < 16`) from a 24-byte chunk as a `Nat`. -/
@[expose] def rejCand (chunk : List (BitVec 8)) (c : Nat) : Nat :=
  let t := c / 2
  let b0 := (chunk.getD (3 * t) 0#8).toNat
  let b1 := (chunk.getD (3 * t + 1) 0#8).toNat
  let b2 := (chunk.getD (3 * t + 2) 0#8).toNat
  if c % 2 == 0 then b0 + (b1 % 16) * 256 else b1 / 16 + b2 * 16

/-- 32-bit zero-extended form of the `c`-th 12-bit candidate in `chunk`. -/
@[expose] def rejCandW32 (chunk : List (BitVec 8)) (c : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (rejCand chunk c)

theorem rejCand_lt_4096 (chunk : List (BitVec 8)) (c : Nat) : rejCand chunk c < 4096 := by
  unfold rejCand; dsimp only
  have h0 : (chunk.getD (3 * (c / 2)) 0#8).toNat < 256 := (chunk.getD _ 0#8).isLt
  have h1 : (chunk.getD (3 * (c / 2) + 1) 0#8).toNat < 256 := (chunk.getD _ 0#8).isLt
  have h2 : (chunk.getD (3 * (c / 2) + 2) 0#8).toNat < 256 := (chunk.getD _ 0#8).isLt
  split <;> omega

/-- Accepted candidates (`< 3329`) among indices `stage, stage + 1, ..., 15` of a 24-byte chunk. -/
@[expose] def rejCandsFrom (chunk : List (BitVec 8)) : Nat → List Nat
  | 16 => []
  | stage =>
    if stage < 16 then
      let c := rejCand chunk stage
      (if c < mlkemQ then [c] else []) ++ rejCandsFrom chunk (stage + 1)
    else []
termination_by stage => 16 - stage

theorem rejCandsFrom_ge_16 (chunk : List (BitVec 8)) {s : Nat} (hs : 16 ≤ s) :
    rejCandsFrom chunk s = [] := by
  unfold rejCandsFrom
  split
  · rfl
  · simp [show ¬(s < 16) by omega]

theorem rejCandsFrom_step (chunk : List (BitVec 8)) {s : Nat} (hs : s < 16) :
    rejCandsFrom chunk s =
      (if rejCand chunk s < mlkemQ then [rejCand chunk s] else []) ++ rejCandsFrom chunk (s + 1) := by
  conv_lhs => unfold rejCandsFrom
  split
  · omega
  · simp [hs]

theorem rejCandsFrom_length_le (chunk : List (BitVec 8)) (s : Nat) :
    (rejCandsFrom chunk s).length ≤ 16 - s := by
  by_cases hs : s < 16
  · rw [rejCandsFrom_step chunk hs, List.length_append]
    have ih := rejCandsFrom_length_le chunk (s + 1)
    split <;> simp <;> omega
  · rw [rejCandsFrom_ge_16 chunk (by omega)]; simp
termination_by 16 - s

theorem rejCandsFrom_0_eq_parseRej12Chunk24 (chunk : List (BitVec 8)) :
    rejCandsFrom chunk 0 = parseRej12Chunk24 chunk := by
  have hPair : ∀ t < 8,
      rejCandsFrom chunk (2 * t) =
        parseRej12Triple
          (chunk.getD (3 * t) 0#8) (chunk.getD (3 * t + 1) 0#8) (chunk.getD (3 * t + 2) 0#8) ++
        rejCandsFrom chunk (2 * (t + 1)) := by
    intro t ht
    rw [rejCandsFrom_step chunk (by omega), rejCandsFrom_step chunk (by omega),
      show 2 * t + 1 + 1 = 2 * (t + 1) by omega, ← List.append_assoc]
    congr 1
    have h0 : rejCand chunk (2 * t) =
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rej12D1
          (chunk.getD (3 * t) 0#8) (chunk.getD (3 * t + 1) 0#8) := by
      unfold rejCand LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rej12D1
      dsimp only; rw [show (2 * t) / 2 = t by omega, show (2 * t) % 2 = 0 by omega]
      simp only [beq_self_eq_true, ↓reduceIte]; omega
    have h1 : rejCand chunk (2 * t + 1) =
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rej12D2
          (chunk.getD (3 * t + 1) 0#8) (chunk.getD (3 * t + 2) 0#8) := by
      unfold rejCand LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rej12D2
      dsimp only; rw [show (2 * t + 1) / 2 = t by omega, show (2 * t + 1) % 2 = 1 by omega]
      simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; omega
    rw [h0, h1]; rfl
  rw [show (0 : Nat) = 2 * 0 from rfl, hPair 0 (by decide), hPair 1 (by decide),
    hPair 2 (by decide), hPair 3 (by decide), hPair 4 (by decide), hPair 5 (by decide),
    hPair 6 (by decide), hPair 7 (by decide), rejCandsFrom_ge_16 chunk (by decide), List.append_nil]
  unfold parseRej12Chunk24
  simp only [List.append_assoc]

/-- Write an optional pending accepted candidate `pend` into `hws` at index `pos`. -/
@[expose] def rejWritePend (hws : List (BitVec 16)) (pos : Nat) (chunk : List (BitVec 8)) :
    Option Nat → List (BitVec 16)
  | none => hws
  | some c => hws.set pos (BitVec.ofNat 16 (rejCand chunk c))

@[simp] theorem rejWritePend_length (hws : List (BitVec 16)) (pos : Nat)
    (chunk : List (BitVec 8)) (pend : Option Nat) :
    (rejWritePend hws pos chunk pend).length = hws.length := by
  cases pend <;> simp [rejWritePend]

/-- Pure fold of `nChunks` consecutive 24-byte chunks of `bs`, stopping once `256 ≤ sampled`. -/
@[expose] def rejChunksFoldPure (bs : List (BitVec 8)) :
    Nat → Nat → List (BitVec 16) → Nat × List (BitVec 16)
  | 0, sampled, hws => (sampled, hws)
  | n + 1, sampled, hws =>
    if sampled < 256 then
      let cs := parseRej12Chunk24 (bs.take 24)
      rejChunksFoldPure (bs.drop 24) n (sampled + cs.length) (rejWriteCandidates hws sampled cs)
    else (sampled, hws)

theorem rejChunksFoldPure_length (bs : List (BitVec 8)) :
    ∀ n sampled hws, (rejChunksFoldPure bs n sampled hws).2.length = hws.length
  | 0, _, _ => rfl
  | n + 1, sampled, hws => by
    unfold rejChunksFoldPure; split
    · rw [rejChunksFoldPure_length, rejWriteCandidates_length]
    · rfl

theorem rejChunksFoldPure_le_271 (bs : List (BitVec 8)) :
    ∀ n sampled hws, sampled ≤ 271 → (rejChunksFoldPure bs n sampled hws).1 ≤ 271
  | 0, _, _, h => h
  | n + 1, sampled, hws, h => by
    unfold rejChunksFoldPure; split
    · next hlt =>
      have hlen := parseRej12Chunk24_length_le_16 (bs.take 24)
      exact rejChunksFoldPure_le_271 (bs.drop 24) n _ _ (by omega)
    · exact h

/-- Symbolic value domain for ML-KEM 24-byte (`16` 12-bit candidates, `q = 3329`) rejection DAGs. -/
inductive RVal where
  | pass (i : Nat)
  | sampled | slotPtr | wbPtr | sampledShl1
  | acc (k : Nat) | accShl1 (k : Nat) | stAddr (k : Nat)
  | ldAddr (i : Nat)
  | b8 (i : Nat) | b64 (i : Nat) | b32 (i : Nat)
  | bShr4 (i : Nat) | bShr4_64 (i : Nat) | bShl4 (i : Nat)
  | c32 (c : Nat) | c64 (c : Nat) | c16 (c : Nat)
  | cSub (c : Nat) (k : BitVec 32) | cEq (c : Nat) (k : BitVec 32) | cNe (c : Nat) (k : BitVec 32)
  | cUge3328 (c : Nat) | cLt (c : Nat) | cGe (c : Nat)
  | const64 (v : BitVec 64) | const32 (v : BitVec 32) | dead
  deriving Repr

@[expose] def RVal.beq : RVal → RVal → Bool
  | .pass i, .pass j => Nat.beq i j
  | .sampled, .sampled => true
  | .slotPtr, .slotPtr => true
  | .wbPtr, .wbPtr => true
  | .sampledShl1, .sampledShl1 => true
  | .acc k, .acc k' => Nat.beq k k'
  | .accShl1 k, .accShl1 k' => Nat.beq k k'
  | .stAddr k, .stAddr k' => Nat.beq k k'
  | .ldAddr i, .ldAddr j => Nat.beq i j
  | .b8 i, .b8 j => Nat.beq i j
  | .b64 i, .b64 j => Nat.beq i j
  | .b32 i, .b32 j => Nat.beq i j
  | .bShr4 i, .bShr4 j => Nat.beq i j
  | .bShr4_64 i, .bShr4_64 j => Nat.beq i j
  | .bShl4 i, .bShl4 j => Nat.beq i j
  | .c32 c, .c32 c' => Nat.beq c c'
  | .c64 c, .c64 c' => Nat.beq c c'
  | .c16 c, .c16 c' => Nat.beq c c'
  | .cSub c k, .cSub c' k' => Nat.beq c c' && Nat.beq k.toNat k'.toNat
  | .cEq c k, .cEq c' k' => Nat.beq c c' && Nat.beq k.toNat k'.toNat
  | .cNe c k, .cNe c' k' => Nat.beq c c' && Nat.beq k.toNat k'.toNat
  | .cUge3328 c, .cUge3328 c' => Nat.beq c c'
  | .cLt c, .cLt c' => Nat.beq c c'
  | .cGe c, .cGe c' => Nat.beq c c'
  | .const64 v, .const64 v' => Nat.beq v.toNat v'.toNat
  | .const32 v, .const32 v' => Nat.beq v.toNat v'.toNat
  | .dead, .dead => true
  | _, _ => false

instance : BEq RVal := ⟨RVal.beq⟩

instance : LawfulBEq RVal where
  eq_of_beq {a b} h := by
    change RVal.beq a b = true at h
    cases a <;> cases b <;> simp only [RVal.beq, Bool.and_eq_true, Nat.beq_eq, Bool.false_eq_true] at h ⊢
    all_goals first
      | (subst h; rfl)
      | exact congrArg _ (BitVec.eq_of_toNat_eq h)
      | (rcases h with ⟨rfl, hk⟩; exact congrArg _ (BitVec.eq_of_toNat_eq hk))
  rfl {a} := by
    change RVal.beq a a = true
    cases a <;> simp [RVal.beq]

@[expose] def RVal.shiftAcc (d : Nat) : RVal → RVal
  | .acc k => .acc (k + d) | .accShl1 k => .accShl1 (k + d) | .stAddr k => .stAddr (k + d) | v => v

@[expose] def RVal.unshiftAcc (d : Nat) : RVal → RVal
  | .acc k => .acc (k - d) | .accShl1 k => .accShl1 (k - d) | .stAddr k => .stAddr (k - d) | v => v

@[expose] def RVal.isLive : RVal → Bool | .dead => false | _ => true

@[expose] def RVal.isW64 : RVal → Bool
  | .sampled | .slotPtr | .wbPtr | .sampledShl1
  | .acc _ | .accShl1 _ | .stAddr _ | .ldAddr _
  | .b64 _ | .bShr4_64 _ | .c64 _ | .const64 _ => true
  | _ => false

/-- Concrete denotation of a live `RVal` as a V5 `Val`. -/
@[expose] def RVal.denote (passVals : List Val) (sampled : Nat) (slotPtr chunkBase : BitVec 64)
    (chunk : List (BitVec 8)) (acc : Nat) : RVal → Val
  | .pass i => passVals.getD i (.int .w64 0#64)
  | .sampled => .int .w64 (BitVec.ofNat 64 sampled)
  | .slotPtr => .int .w64 slotPtr
  | .wbPtr => .int .w64 (slotPtr + BitVec.ofNat 64 (2 * sampled))
  | .sampledShl1 => .int .w64 (BitVec.ofNat 64 (2 * sampled))
  | .acc k => .int .w64 (BitVec.ofNat 64 (acc + k))
  | .accShl1 k => .int .w64 (BitVec.ofNat 64 (2 * (acc + k)))
  | .stAddr k => .int .w64 (slotPtr + BitVec.ofNat 64 (2 * (sampled + (acc + k))))
  | .ldAddr i => .int .w64 (chunkBase + BitVec.ofNat 64 i)
  | .b8 i => .int .w8 (chunk.getD i 0#8)
  | .b64 i => .int .w64 ((chunk.getD i 0#8).zeroExtend 64)
  | .b32 i => .int .w32 ((chunk.getD i 0#8).zeroExtend 32)
  | .bShr4 i => .int .w32 ((chunk.getD i 0#8).zeroExtend 32 >>> 4)
  | .bShr4_64 i => .int .w64 (((chunk.getD i 0#8).zeroExtend 32 >>> 4).zeroExtend 64)
  | .bShl4 i => .int .w32 ((chunk.getD i 0#8).zeroExtend 32 <<< 4)
  | .c32 c => .int .w32 (rejCandW32 chunk c)
  | .c64 c => .int .w64 ((rejCandW32 chunk c).zeroExtend 64)
  | .c16 c => .int .w16 (BitVec.ofNat 16 (rejCand chunk c))
  | .cSub c k => .int .w32 (rejCandW32 chunk c - k)
  | .cEq c k => .bool (evalCmpPred .eq .w32 (rejCandW32 chunk c - k) 0#32)
  | .cNe c k => .bool (!evalCmpPred .eq .w32 (rejCandW32 chunk c - k) 0#32)
  | .cUge3328 c => .bool (evalCmpPred .uge .w32 (rejCandW32 chunk c) 3328#32)
  | .cLt c => .bool (decide (rejCand chunk c < mlkemQ))
  | .cGe c => .bool (!decide (rejCand chunk c < mlkemQ))
  | .const64 v => .int .w64 v
  | .const32 v => .int .w32 v
  | .dead => .bool false

@[expose] def RVal.Matches (passVals : List Val) (sampled : Nat) (slotPtr chunkBase : BitVec 64)
    (chunk : List (BitVec 8)) (acc : Nat) : RVal → Val → Prop
  | .dead, _ => True
  | rv, v => v = rv.denote passVals sampled slotPtr chunkBase chunk acc

@[expose] def REnvMatches (passVals : List Val) (sampled : Nat) (slotPtr chunkBase : BitVec 64)
    (chunk : List (BitVec 8)) (acc : Nat) : List RVal → List Val → Prop :=
  List.Forall₂ (RVal.Matches passVals sampled slotPtr chunkBase chunk acc)

theorem rval_denote_shiftAcc (passVals : List Val) (sampled : Nat) (slotPtr chunkBase : BitVec 64)
    (chunk : List (BitVec 8)) (acc d : Nat) (v : RVal) :
    (v.shiftAcc d).denote passVals sampled slotPtr chunkBase chunk acc =
      v.denote passVals sampled slotPtr chunkBase chunk (acc + d) := by
  cases v <;> simp only [RVal.shiftAcc, RVal.denote]
  · congr 2; omega
  · congr 2; omega
  · congr 3; omega

@[expose] def rEnvGet : List RVal → Nat → RVal
  | [], _ => .dead | v :: _, 0 => v | _ :: rest, i + 1 => rEnvGet rest i

private theorem rEnvMatches_get {passVals env : List Val} {sampled acc : Nat}
    {slotPtr chunkBase : BitVec 64} {chunk : List (BitVec 8)} {senv : List RVal}
    (h : REnvMatches passVals sampled slotPtr chunkBase chunk acc senv env) (i : Nat) :
    (rEnvGet senv i).Matches passVals sampled slotPtr chunkBase chunk acc (envGet env i) := by
  induction h generalizing i with
  | nil => simp [rEnvGet, RVal.Matches]
  | cons h0 _ ih => cases i with | zero => exact h0 | succ j => exact ih j

private theorem rEnvMatches_map {passVals : List Val} {sampled acc : Nat}
    {slotPtr chunkBase : BitVec 64} {chunk : List (BitVec 8)} (ss : List RVal) :
    REnvMatches passVals sampled slotPtr chunkBase chunk acc ss
      (ss.map (RVal.denote passVals sampled slotPtr chunkBase chunk acc)) := by
  induction ss with
  | nil => exact .nil
  | cons s _ ih => refine .cons ?_ ih; cases s <;> simp [RVal.Matches]

/-- Decidable edge-argument compatibility (`actual` denotes `expected` at `acc + delta`). -/
@[expose] def rValCompat (accIsZero : Bool) (delta : Nat) (actual expected : RVal) : Bool :=
  expected.isLive &&
  ((actual == expected.shiftAcc delta) ||
   (accIsZero &&
    match actual, expected with
    | .const64 v, .acc k => v == BitVec.ofNat 64 (k + delta)
    | .const64 v, .accShl1 k => v == BitVec.ofNat 64 (2 * (k + delta))
    | .wbPtr, .stAddr 0 => delta == 0
    | _, _ => false))

@[expose] def rArgsCompat (accIsZero : Bool) (delta : Nat) : List RVal → List RVal → Bool
  | [], [] => true
  | a :: restA, e :: es => rValCompat accIsZero delta a e && rArgsCompat accIsZero delta restA es
  | _, _ => false

private theorem rValCompat_sound {passVals : List Val} {sampled acc delta : Nat}
    {slotPtr chunkBase : BitVec 64} {chunk : List (BitVec 8)} {accIsZero : Bool}
    {actual expected : RVal} {v : Val}
    (hAz : accIsZero = true → acc = 0)
    (hC : rValCompat accIsZero delta actual expected = true)
    (hM : actual.Matches passVals sampled slotPtr chunkBase chunk acc v) :
    v = expected.denote passVals sampled slotPtr chunkBase chunk (acc + delta) := by
  unfold rValCompat at hC
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hC
  rcases hC with ⟨hLive, hEq | ⟨hAzT, hSp⟩⟩
  · subst hEq
    have hActLive : (expected.shiftAcc delta).isLive = true := by
      cases expected <;> simp_all [RVal.shiftAcc, RVal.isLive]
    have hLiveEq : ∀ (r : RVal), r.isLive = true →
        r.Matches passVals sampled slotPtr chunkBase chunk acc v →
        v = r.denote passVals sampled slotPtr chunkBase chunk acc := fun r hl hm => by
      cases r with | dead => cases hl | _ => exact hm
    rw [hLiveEq _ hActLive hM, rval_denote_shiftAcc]
  · have hAcc0 : acc = 0 := hAz hAzT; subst hAcc0
    split at hSp
    · simp only [beq_iff_eq] at hSp; subst hSp; simpa [RVal.Matches, RVal.denote, Nat.add_comm] using hM
    · simp only [beq_iff_eq] at hSp; subst hSp; simpa [RVal.Matches, RVal.denote, Nat.add_comm] using hM
    · simp only [beq_iff_eq] at hSp; subst hSp; simpa [RVal.Matches, RVal.denote] using hM
    · cases hSp

private theorem rArgsCompat_sound {passVals env : List Val} {sampled acc delta : Nat}
    {slotPtr chunkBase : BitVec 64} {chunk : List (BitVec 8)} {accIsZero : Bool}
    {senv : List RVal} (hAz : accIsZero = true → acc = 0)
    (hEnv : REnvMatches passVals sampled slotPtr chunkBase chunk acc senv env) :
    ∀ {argIdxs : List VarId} {expected : List RVal},
      rArgsCompat accIsZero delta (argIdxs.map (rEnvGet senv)) expected = true →
      envGetList env argIdxs =
        expected.map (RVal.denote passVals sampled slotPtr chunkBase chunk (acc + delta))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [rArgsCompat] at h
  | _ :: _, [], h => by simp [rArgsCompat] at h
  | i :: is, e :: es, h => by
    simp only [List.map_cons, rArgsCompat, Bool.and_eq_true] at h
    change envGet env i :: envGetList env is = _
    rw [rValCompat_sound hAz h.1 (rEnvMatches_get hEnv i), rArgsCompat_sound hAz hEnv h.2]; rfl

/-- Pure-op symbolic transfer function for ML-KEM 24-byte rejection sampling (`q = 3329`). -/
@[expose] def simRejPure (accIsZero : Bool) (op : CorePureOp) (args : List RVal) : Option RVal :=
  match op, args with
  | .const .w64 v, [] => some (.const64 v)
  | .const .w32 v, [] => some (.const32 v)
  | .zext .w8 .w64, [.b8 i] => some (.b64 i)
  | .zext .w32 .w64, [.const32 v] =>
    if accIsZero && v == 1#32 then some (.acc 1) else some (.const64 (v.zeroExtend 64))
  | .zext .w32 .w64, [.c32 c] => some (.c64 c)
  | .zext .w32 .w64, [.bShr4 i] => some (.bShr4_64 i)
  | .trunc .w64 .w32, [.b64 i] => some (.b32 i)
  | .trunc .w64 .w32, [.c64 c] => some (.c32 c)
  | .trunc .w64 .w32, [.bShr4_64 i] => some (.bShr4 i)
  | .trunc .w64 .w16, [.c64 c] => some (.c16 c)
  | .insertBits .w32 8 4, [.b32 i, .b32 j] =>
    if j == i + 1 && i % 3 == 0 && i < 24 then some (.c32 (2 * (i / 3))) else none
  | .bin .add .w64, [.ldAddr off, .const64 c] | .bin .add .w64, [.const64 c, .ldAddr off] =>
    let off' := (BitVec.ofNat 64 off + c).toNat
    if off' < 24 then some (.ldAddr off') else none
  | .bin .add .w64, [.slotPtr, .sampledShl1] | .bin .add .w64, [.sampledShl1, .slotPtr] => some .wbPtr
  | .bin .add .w64, [.wbPtr, .accShl1 k] | .bin .add .w64, [.accShl1 k, .wbPtr] => some (.stAddr k)
  | .bin .add .w64, [.acc k, .const64 c] | .bin .add .w64, [.const64 c, .acc k] =>
    if c.toNat < 32 then some (.acc (k + c.toNat)) else none
  | .bin .shl .w64, [.sampled, .const64 c] => if c == 1#64 then some .sampledShl1 else none
  | .bin .shl .w64, [.acc k, .const64 c] => if c == 1#64 then some (.accShl1 k) else none
  | .bin .or .w64, [.const64 a, .const64 b] =>
    if accIsZero && a == 0#64 && b == 0#64 then some (.acc 0) else some (.const64 (a ||| b))
  | .bin .or .w64, [.const64 a, x] => if a == 0#64 && x.isW64 then some x else none
  | .bin .or .w64, [x, .const64 b] => if b == 0#64 && x.isW64 then some x else none
  | .bin .lshr .w32, [.b32 i, .const32 c] => if c == 4#32 then some (.bShr4 i) else none
  | .bin .shl .w32, [.b32 i, .const32 c] => if c == 4#32 then some (.bShl4 i) else none
  | .bin .or .w32, [.bShr4 i, .bShl4 j] | .bin .or .w32, [.bShl4 j, .bShr4 i] =>
    if j == i + 1 && i % 3 == 1 && i < 24 then some (.c32 (2 * (i / 3) + 1)) else none
  | .bin .sub .w32, [.c32 c, .const32 k] => some (.cSub c k)
  | .cmp .slt .w32, [_, _] => some .dead
  | .cmp .eq .w32, [.cSub c k, .const32 z] | .cmp .eq .w32, [.const32 z, .cSub c k] =>
    if z == 0#32 then some (.cEq c k) else some .dead
  | .cmp .eq .w32, [_, _] => some .dead
  | .cmp .uge .w32, [.c32 c, .const32 k] =>
    if k == 3329#32 then some (.cGe c) else if k == 3328#32 then some (.cUge3328 c) else some .dead
  | .ovf .subS .w32, [_, _] => some .dead
  | .boolNot, [.cGe c] => some (.cLt c)
  | .boolNot, [.cLt c] => some (.cGe c)
  | .boolNot, [.cEq c k] => some (.cNe c k)
  | .boolAnd, [.cUge3328 c1, .cNe c2 k] | .boolAnd, [.cNe c2 k, .cUge3328 c1] =>
    if c1 == c2 && k == 3328#32 then some (.cGe c1) else none
  | _, _ => none

private theorem bvInsertBits_8_4_eq_rejCandW32 (chunk : List (BitVec 8)) {i : Nat}
    (hMod : i % 3 = 0) :
    bvInsertBits 8 4 ((chunk.getD i 0#8).zeroExtend 32) ((chunk.getD (i + 1) 0#8).zeroExtend 32) =
      rejCandW32 chunk (2 * (i / 3)) := by
  have hi0 : 3 * (i / 3) = i := by omega
  have hi1 : 3 * (i / 3) + 1 = i + 1 := by omega
  simp only [rejCandW32, rejCand, show (2 * (i / 3)) / 2 = i / 3 by omega,
    show (2 * (i / 3)) % 2 = 0 by omega, beq_self_eq_true, ↓reduceIte, hi0]
  generalize chunk.getD i 0#8 = b0; generalize chunk.getD (i + 1) 0#8 = b1
  have h0 : BitVec.ofNat 32 (b0.toNat + b1.toNat % 16 * 256) =
      b0.zeroExtend 32 + ((b1.zeroExtend 32 &&& 15#32) <<< 8) := by
    apply BitVec.eq_of_toNat_eq
    have hb0 : b0.toNat < 256 := b0.isLt; have hb1 : b1.toNat < 256 := b1.isLt
    have hAnd : b1.toNat &&& 15 = b1.toNat % 16 := by simpa using Nat.and_two_pow_sub_one_eq_mod b1.toNat 4
    have hSh : (b1.toNat % 16) <<< 8 = (b1.toNat % 16) * 256 := by rw [Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_and, show (15#32 : BitVec 32).toNat = 15 from rfl,
      Nat.mod_eq_of_lt (by omega : b0.toNat + b1.toNat % 16 * 256 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 32), hAnd, hSh,
      Nat.mod_eq_of_lt (by omega : b1.toNat % 16 * 256 < 2 ^ 32)]
  rw [h0]; unfold bvInsertBits; bv_solve

private theorem lsr4_orr_lsl4_eq_rejCandW32 (chunk : List (BitVec 8)) {i : Nat}
    (hMod : i % 3 = 1) :
    ((chunk.getD i 0#8).zeroExtend 32 >>> 4) ||| ((chunk.getD (i + 1) 0#8).zeroExtend 32 <<< 4) =
      rejCandW32 chunk (2 * (i / 3) + 1) := by
  have hi1 : 3 * (i / 3) + 1 = i := by omega
  have hi2 : 3 * (i / 3) + 2 = i + 1 := by omega
  simp only [rejCandW32, rejCand, show (2 * (i / 3) + 1) / 2 = i / 3 by omega,
    show (2 * (i / 3) + 1) % 2 = 1 by omega, show (1 == 0) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, hi1, hi2]
  generalize chunk.getD i 0#8 = b1; generalize chunk.getD (i + 1) 0#8 = b2
  have h0 : BitVec.ofNat 32 (b1.toNat / 16 + b2.toNat * 16) =
      (b1.zeroExtend 32 >>> 4) + (b2.zeroExtend 32 <<< 4) := by
    apply BitVec.eq_of_toNat_eq
    have hb1 : b1.toNat < 256 := b1.isLt; have hb2 : b2.toNat < 256 := b2.isLt
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_shiftLeft,
      Nat.mod_eq_of_lt (by omega : b1.toNat / 16 + b2.toNat * 16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b2.toNat < 2 ^ 32),
      show b1.toNat >>> 4 = b1.toNat / 16 from by rw [Nat.shiftRight_eq_div_pow],
      show b2.toNat <<< 4 = b2.toNat * 16 from by rw [Nat.shiftLeft_eq],
      Nat.mod_eq_of_lt (by omega : b2.toNat * 16 < 2 ^ 32)]
  rw [h0]; bv_solve

private theorem rejCandW32_uge_3329 (chunk : List (BitVec 8)) (c : Nat) :
    evalCmpPred .uge .w32 (rejCandW32 chunk c) 3329#32 = !decide (rejCand chunk c < mlkemQ) := by
  have hlt := rejCand_lt_4096 chunk c
  simp only [evalCmpPred, rejCandW32, mlkemQ, BitVec.ule, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : rejCand chunk c < 2 ^ 32),
    show (3329 : Nat) % 2 ^ 32 = 3329 by decide]
  by_cases h : rejCand chunk c < 3329
  · simp [h, show ¬(3329 ≤ rejCand chunk c) by omega]
  · simp [h, show 3329 ≤ rejCand chunk c by omega]

private theorem rejCandW32_uge3328_and_ne3328 (chunk : List (BitVec 8)) (c : Nat) :
    (evalCmpPred .uge .w32 (rejCandW32 chunk c) 3328#32 &&
      !evalCmpPred .eq .w32 (rejCandW32 chunk c - 3328#32) 0#32) =
      !decide (rejCand chunk c < mlkemQ) := by
  have hlt := rejCand_lt_4096 chunk c
  have hSub0 : evalCmpPred .eq .w32 (rejCandW32 chunk c - 3328#32) 0#32 = decide (rejCand chunk c = 3328) := by
    dsimp only [evalCmpPred]
    by_cases he : rejCand chunk c = 3328
    · simp [rejCandW32, he]
    · simp only [he, decide_false, beq_eq_false_iff_ne]
      intro hEq
      have h1 : rejCandW32 chunk c = 3328#32 := by
        have := congrArg (· + 3328#32) hEq; simpa [BitVec.sub_add_cancel] using this
      have h2 := congrArg BitVec.toNat h1
      simp only [rejCandW32, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rejCand chunk c < 2 ^ 32),
        show (3328 : Nat) % 2 ^ 32 = 3328 by decide] at h2
      exact he h2
  rw [hSub0]
  simp only [evalCmpPred, rejCandW32, mlkemQ, BitVec.ule, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : rejCand chunk c < 2 ^ 32),
    show (3328 : Nat) % 2 ^ 32 = 3328 by decide]
  by_cases h1 : rejCand chunk c < 3328
  · simp [show ¬(3328 ≤ rejCand chunk c) by omega, show rejCand chunk c < 3329 by omega]
  · by_cases h2 : rejCand chunk c = 3328
    · simp [h2]
    · simp only [h2, decide_false, Bool.not_false, Bool.and_true]
      simp [show 3328 ≤ rejCand chunk c by omega, show ¬(rejCand chunk c < 3329) by omega]

private theorem rval_isW64_denote {passVals : List Val} {sampled acc : Nat}
    {slotPtr chunkBase : BitVec 64} {chunk : List (BitVec 8)} {x : RVal} (hw : x.isW64 = true) :
    ∃ u : BitVec 64, x.denote passVals sampled slotPtr chunkBase chunk acc = .int .w64 u := by
  cases x <;> simp [RVal.isW64] at hw <;> exact ⟨_, rfl⟩

private theorem simRejPure_sound
    {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {passVals : List Val} {sampled acc : Nat} {slotPtr chunkBase : BitVec 64}
    {chunk : List (BitVec 8)} {accIsZero : Bool} (hAz : accIsZero = true → acc = 0)
    {op : CorePureOp} {sargs : List RVal} {vargs : List Val} {res : RVal}
    (hStep : simRejPure accIsZero op sargs = some res)
    (hM : REnvMatches passVals sampled slotPtr chunkBase chunk acc sargs vargs) :
    res.Matches passVals sampled slotPtr chunkBase chunk acc (evalCorePureOp symAddr ab tls op vargs) := by
  unfold simRejPure at hStep
  split at hStep
  · cases hStep; cases hM; rfl
  · cases hStep; cases hM; rfl
  · cases hStep; rcases hM with _ | ⟨ha, ⟨⟩⟩; rw [ha]; rfl
  · rcases hM with _ | ⟨ha, ⟨⟩⟩; rw [ha]
    split at hStep
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hStep; rw [hAz hc.1, hc.2]; rfl
    · cases hStep; rfl
  · cases hStep; rcases hM with _ | ⟨ha, ⟨⟩⟩; rw [ha]; rfl
  · cases hStep; rcases hM with _ | ⟨ha, ⟨⟩⟩; rw [ha]; rfl
  · cases hStep; rcases hM with _ | ⟨ha, ⟨⟩⟩; rw [ha]
    simp only [RVal.Matches, RVal.denote, evalCorePureOp, ProofLib.V4.argAt, Val.asInt]; congr 1; bv_solve
  · cases hStep; rcases hM with _ | ⟨ha, ⟨⟩⟩; rw [ha]
    simp only [RVal.Matches, RVal.denote, evalCorePureOp, ProofLib.V4.argAt, Val.asInt]; congr 1; bv_solve
  · cases hStep; rcases hM with _ | ⟨ha, ⟨⟩⟩; rw [ha]
    simp only [RVal.Matches, RVal.denote, evalCorePureOp, ProofLib.V4.argAt, Val.asInt]; congr 1; bv_solve
  · rename_i c; cases hStep; rcases hM with _ | ⟨ha, ⟨⟩⟩; rw [ha]
    change Val.int .w16 (((rejCandW32 chunk c).zeroExtend 64).truncate 16) =
      Val.int .w16 (BitVec.ofNat 16 (rejCand chunk c))
    congr 1; apply BitVec.eq_of_toNat_eq; have hlt := rejCand_lt_4096 chunk c
    simp only [rejCandW32, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · rename_i i j; rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep; swap; · cases hStep
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hStep; rw [hc.1.1]
    simpa [RVal.Matches, RVal.denote, evalCorePureOp, ProofLib.V4.argAt, Val.asInt] using
      bvInsertBits_8_4_eq_rejCandW32 chunk hc.1.2
  · rename_i off c; rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    dsimp only at hStep; split at hStep; swap; · cases hStep
    cases hStep
    change Val.int .w64 ((chunkBase + BitVec.ofNat 64 off) + c) =
      Val.int .w64 (chunkBase + BitVec.ofNat 64 (BitVec.ofNat 64 off + c).toNat)
    congr 1; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
  · rename_i c off; rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    dsimp only at hStep; split at hStep; swap; · cases hStep
    cases hStep
    change Val.int .w64 (c + (chunkBase + BitVec.ofNat 64 off)) =
      Val.int .w64 (chunkBase + BitVec.ofNat 64 (BitVec.ofNat 64 off + c).toNat)
    congr 1; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm c, BitVec.add_assoc]
  · cases hStep; rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]; rfl
  · cases hStep; rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    simp [RVal.Matches, RVal.denote, evalCorePureOp, evalBinOp, ProofLib.V4.argAt, Val.asInt, BitVec.add_comm]
  · rename_i k; cases hStep; rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    change Val.int .w64 ((slotPtr + BitVec.ofNat 64 (2 * sampled)) + BitVec.ofNat 64 (2 * (acc + k))) =
      Val.int .w64 (slotPtr + BitVec.ofNat 64 (2 * (sampled + (acc + k))))
    congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  · rename_i k; cases hStep; rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    change Val.int .w64 (BitVec.ofNat 64 (2 * (acc + k)) + (slotPtr + BitVec.ofNat 64 (2 * sampled))) =
      Val.int .w64 (slotPtr + BitVec.ofNat 64 (2 * (sampled + (acc + k))))
    congr 1; rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  · rename_i k c; rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep; swap; · cases hStep
    cases hStep
    change Val.int .w64 (BitVec.ofNat 64 (acc + k) + c) = Val.int .w64 (BitVec.ofNat 64 (acc + (k + c.toNat)))
    have hc : BitVec.ofNat 64 c.toNat = c := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    congr 1; conv_lhs => rw [← hc]
    rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  · rename_i c k; rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep; swap; · cases hStep
    cases hStep
    change Val.int .w64 (c + BitVec.ofNat 64 (acc + k)) = Val.int .w64 (BitVec.ofNat 64 (acc + (k + c.toNat)))
    have hc : BitVec.ofNat 64 c.toNat = c := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    congr 1; conv_lhs => rw [BitVec.add_comm, ← hc]
    rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  · rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep; swap; · cases hStep
    rename_i hc; rw [eq_of_beq hc]; cases hStep
    simp only [RVal.Matches, RVal.denote, evalCorePureOp, evalBinOp, ProofLib.V4.argAt, Val.asInt]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.shiftLeft_eq]; simp [Nat.mul_comm]
  · rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep; swap; · cases hStep
    rename_i hc; rw [eq_of_beq hc]; cases hStep
    simp only [RVal.Matches, RVal.denote, evalCorePureOp, evalBinOp, ProofLib.V4.argAt, Val.asInt]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.shiftLeft_eq]; simp [Nat.mul_comm]
  · rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hStep; rw [hAz hc.1.1, hc.1.2, hc.2]
      simp [RVal.Matches, RVal.denote, evalCorePureOp, evalBinOp, ProofLib.V4.argAt, Val.asInt]
    · cases hStep; rfl
  · rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩
    split at hStep; swap; · cases hStep
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hStep
    obtain ⟨u, hu⟩ := rval_isW64_denote (passVals := passVals) (sampled := sampled)
      (slotPtr := slotPtr) (chunkBase := chunkBase) (chunk := chunk) (acc := acc) hc.2
    have hLive : res ≠ .dead := by intro h; subst h; simp [RVal.isW64] at hc
    have hxb : ∀ vb, res.Matches passVals sampled slotPtr chunkBase chunk acc vb → vb = Val.int .w64 u := by
      intro vb hvb; cases res with | dead => exact absurd rfl hLive | _ => exact hvb.trans hu
    rw [ha, hc.1, hxb _ hb]
    have hEv : evalCorePureOp symAddr ab tls (.bin .or .w64) [Val.int .w64 0#64, Val.int .w64 u] = Val.int .w64 u := by
      change Val.int .w64 (0#64 ||| u) = Val.int .w64 u; simp
    change res.Matches passVals sampled slotPtr chunkBase chunk acc
      (evalCorePureOp symAddr ab tls (.bin .or .w64) [Val.int .w64 0#64, Val.int .w64 u])
    rw [hEv]; cases res with | dead => exact absurd rfl hLive | _ => exact hu.symm
  · rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩
    split at hStep; swap; · cases hStep
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hStep
    obtain ⟨u, hu⟩ := rval_isW64_denote (passVals := passVals) (sampled := sampled)
      (slotPtr := slotPtr) (chunkBase := chunkBase) (chunk := chunk) (acc := acc) hc.2
    have hLive : res ≠ .dead := by intro h; subst h; simp [RVal.isW64] at hc
    have hxa : ∀ va, res.Matches passVals sampled slotPtr chunkBase chunk acc va → va = Val.int .w64 u := by
      intro va hva; cases res with | dead => exact absurd rfl hLive | _ => exact hva.trans hu
    rw [hb, hc.1, hxa _ ha]
    have hEv : evalCorePureOp symAddr ab tls (.bin .or .w64) [Val.int .w64 u, Val.int .w64 0#64] = Val.int .w64 u := by
      change Val.int .w64 (u ||| 0#64) = Val.int .w64 u; simp
    change res.Matches passVals sampled slotPtr chunkBase chunk acc
      (evalCorePureOp symAddr ab tls (.bin .or .w64) [Val.int .w64 u, Val.int .w64 0#64])
    rw [hEv]; cases res with | dead => exact absurd rfl hLive | _ => exact hu.symm
  · rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep; swap; · cases hStep
    rename_i hc; rw [eq_of_beq hc]; cases hStep
    dsimp only [RVal.Matches, RVal.denote, evalCorePureOp, evalBinOp, ProofLib.V4.argAt, Val.asInt]
    rfl
  · rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep; swap; · cases hStep
    rename_i hc; rw [eq_of_beq hc]; cases hStep
    dsimp only [RVal.Matches, RVal.denote, evalCorePureOp, evalBinOp, ProofLib.V4.argAt, Val.asInt]
    rfl
  · rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep; swap; · cases hStep
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hStep; rw [hc.1.1]
    simpa [RVal.Matches, RVal.denote, evalCorePureOp, evalBinOp, ProofLib.V4.argAt, Val.asInt] using
      lsr4_orr_lsl4_eq_rejCandW32 chunk hc.1.2
  · rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep; swap; · cases hStep
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hStep; rw [hc.1.1]
    simpa [RVal.Matches, RVal.denote, evalCorePureOp, evalBinOp, ProofLib.V4.argAt, Val.asInt,
      BitVec.or_comm] using lsr4_orr_lsl4_eq_rejCandW32 chunk hc.1.2
  · cases hStep; rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]; rfl
  · cases hStep; trivial
  · rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep
    · rename_i hz; rw [eq_of_beq hz]; cases hStep; rfl
    · cases hStep; trivial
  · rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep
    · rename_i hz; rw [eq_of_beq hz]; cases hStep
      simp [RVal.Matches, RVal.denote, evalCorePureOp, evalCmpPred, ProofLib.V4.argAt, Val.asInt, eq_comm]
    · cases hStep; trivial
  · cases hStep; trivial
  · rename_i c _; rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep
    · rename_i hk; rw [eq_of_beq hk]; cases hStep
      simpa [RVal.Matches, RVal.denote, evalCorePureOp, ProofLib.V4.argAt, Val.asInt] using
        rejCandW32_uge_3329 chunk c
    · split at hStep
      · rename_i hk; rw [eq_of_beq hk]; cases hStep; rfl
      · cases hStep; trivial
  · cases hStep; trivial
  · cases hStep; rcases hM with _ | ⟨ha, ⟨⟩⟩; rw [ha]; simp [RVal.Matches, RVal.denote, evalCorePureOp, ProofLib.V4.argAt]
  · cases hStep; rcases hM with _ | ⟨ha, ⟨⟩⟩; rw [ha]; rfl
  · cases hStep; rcases hM with _ | ⟨ha, ⟨⟩⟩; rw [ha]; rfl
  · rename_i _ c2 _; rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep; swap; · cases hStep
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hStep; rw [hc.1, hc.2]
    simpa [RVal.Matches, RVal.denote, evalCorePureOp, ProofLib.V4.argAt] using
      rejCandW32_uge3328_and_ne3328 chunk c2
  · rename_i c2 _ _; rcases hM with _ | ⟨ha, _ | ⟨hb, ⟨⟩⟩⟩; rw [ha, hb]
    split at hStep; swap; · cases hStep
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hStep; rw [hc.1, hc.2]
    simpa [RVal.Matches, RVal.denote, evalCorePureOp, ProofLib.V4.argAt, Bool.and_comm] using
      rejCandW32_uge3328_and_ne3328 chunk c2
  · cases hStep

/-- Symbolic op stepper for rejection-sampling basic blocks, collecting `.store .w16` writes. -/
@[expose] def simRejOps (accIsZero : Bool) :
    List Op → List RVal → Option (List RVal × List (RVal × RVal))
  | [], env => some (env, [])
  | op :: rest, env =>
    match op with
    | .pure pOp argIdxs =>
      match simRejPure accIsZero pOp (argIdxs.map (rEnvGet env)) with
      | some v => simRejOps accIsZero rest (v :: env) | none => none
    | .load .w8 addrIdx =>
      match rEnvGet env addrIdx with
      | .ldAddr i => if i < 24 then simRejOps accIsZero rest (.b8 i :: env) else none
      | _ => none
    | .store .w16 addrIdx valIdx =>
      match simRejOps accIsZero rest env with
      | some (env', sts) => some (env', (rEnvGet env addrIdx, rEnvGet env valIdx) :: sts)
      | none => none
    | _ => none

@[expose] def checkRejStores (accIsZero : Bool) (pend : Option Nat) (sts : List (RVal × RVal)) : Bool :=
  match pend, sts with
  | none, [] => true
  | some c, [(a, .c16 c')] =>
    c < 16 && c == c' && ((a == .stAddr 0) || (accIsZero && a == .wbPtr))
  | _, _ => false

/-- One node in a 24-byte rejection-sampling DAG (`stage ∈ 0..16`, optional pending store). -/
structure RejNode where
  bid : BlockId
  envIn : List RVal
  stage : Nat
  pend : Option Nat
  accIsZero : Bool
  deriving Repr

@[expose] def RejNode.beq (a b : RejNode) : Bool :=
  a.bid == b.bid && a.envIn == b.envIn && a.stage == b.stage &&
  a.pend == b.pend && a.accIsZero == b.accIsZero

instance : BEq RejNode := ⟨RejNode.beq⟩

instance : LawfulBEq RejNode where
  eq_of_beq {a b} h := by
    cases a; cases b
    change RejNode.beq _ _ = true at h
    simp only [RejNode.beq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
  rfl {a} := by
    cases a; change RejNode.beq _ _ = true
    simp [RejNode.beq]

@[expose] def checkRejNode (fn : V4Fn) (exitBid : BlockId) (exitEnv : List RVal)
    (node : RejNode) (rest : List RejNode) : Bool :=
  match fn.blocks[node.bid]? with
  | none => false
  | some blk =>
    match simRejOps node.accIsZero blk.ops node.envIn.reverse with
    | none => false
    | some (envOut, sts) =>
      match blk.term with
      | .br tgt argIdxs =>
        let outArgs := argIdxs.map (rEnvGet envOut)
        let delta := if node.pend.isSome then 1 else 0
        if tgt == exitBid then
          node.stage == 16 && checkRejStores node.accIsZero node.pend sts &&
            rArgsCompat node.accIsZero delta outArgs exitEnv
        else
          (checkRejStores node.accIsZero node.pend sts &&
            rest.any fun n' =>
              n'.bid == tgt && n'.stage == node.stage && n'.pend == none &&
              (!n'.accIsZero || (node.accIsZero && node.pend.isNone)) &&
              rArgsCompat node.accIsZero delta outArgs n'.envIn) ||
          (sts.isEmpty &&
            rest.any fun n' =>
              n'.bid == tgt && n'.stage == node.stage && n'.pend == node.pend &&
              (!n'.accIsZero || node.accIsZero) &&
              rArgsCompat node.accIsZero 0 outArgs n'.envIn)
      | .condBr cIdx tBid tArgs fBid fArgs =>
        let delta := if node.pend.isSome then 1 else 0
        if !(node.stage < 16 && checkRejStores node.accIsZero node.pend sts) then false
        else
          let tOut := tArgs.map (rEnvGet envOut)
          let fOut := fArgs.map (rEnvGet envOut)
          let azAllow (n' : RejNode) : Bool := !n'.accIsZero || (node.accIsZero && node.pend.isNone)
          let checkPair (accBid : BlockId) (accOut : List RVal) (rejBid : BlockId) (rejOut : List RVal) : Bool :=
            let accOk := rest.any fun n' =>
              n'.bid == accBid && n'.stage == node.stage + 1 && n'.pend == some node.stage &&
              azAllow n' && rArgsCompat node.accIsZero delta accOut n'.envIn
            let rejOk :=
              if rejBid == exitBid then
                node.stage == 15 && rArgsCompat node.accIsZero delta rejOut exitEnv
              else
                rest.any fun n' =>
                  n'.bid == rejBid && n'.stage == node.stage + 1 && n'.pend == none &&
                  azAllow n' && rArgsCompat node.accIsZero delta rejOut n'.envIn
            accOk && rejOk
          match rEnvGet envOut cIdx with
          | .cLt c => c == node.stage && checkPair tBid tOut fBid fOut
          | .cGe c => c == node.stage && checkPair fBid fOut tBid tOut
          | _ => false
      | _ => false

@[expose] def checkRejNodesSpec (fn : V4Fn) (exitBid : BlockId) (exitEnv : List RVal) : List RejNode → Bool
  | [] => true
  | node :: rest => checkRejNode fn exitBid exitEnv node rest && checkRejNodesSpec fn exitBid exitEnv rest

@[expose] def optNatBeq : Option Nat → Option Nat → Bool
  | none, none => true
  | some a, some b => Nat.beq a b
  | _, _ => false

private theorem optNatBeq_eq_beq (a b : Option Nat) : optNatBeq a b = (a == b) := by
  cases a <;> cases b <;> rfl

structure Chunk8 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α

private theorem nat_blt_add_right_false (j k : Nat) : Nat.blt (j + k) k = false :=
  Bool.eq_false_iff.mpr (by simp [Nat.blt_eq])

private theorem nat_sub_add_right (j k : Nat) : Nat.sub (j + k) k = j :=
  Nat.add_sub_cancel j k

@[expose] def Chunk8.get {α : Type} (c : Chunk8 α) (r : Nat) : α :=
  match r with
  | 0 => c.v0
  | r + 1 => match r with
    | 0 => c.v1
    | r + 1 => match r with
      | 0 => c.v2
      | r + 1 => match r with
        | 0 => c.v3
        | r + 1 => match r with
          | 0 => c.v4
          | r + 1 => match r with
            | 0 => c.v5
            | r + 1 => match r with
              | 0 => c.v6
              | _ => c.v7

@[expose] def chunk8ListToList {α : Type} : List (Chunk8 α) → List α
  | [] => []
  | c :: rest => c.v0 :: c.v1 :: c.v2 :: c.v3 :: c.v4 :: c.v5 :: c.v6 :: c.v7 :: chunk8ListToList rest

@[expose] def chunk8ListGet? {α : Type} : List (Chunk8 α) → Nat → Nat → Option α
  | [], _, _ => none
  | c :: _, 0, r => some (c.get r)
  | _ :: rest, q + 1, r => chunk8ListGet? rest q r

private theorem chunk8ListGet?_eq {α : Type} :
    ∀ (cs : List (Chunk8 α)) (q r : Nat), r < 8 →
      chunk8ListGet? cs q r = (chunk8ListToList cs)[8 * q + r]?
  | [], _, _, _ => by simp [chunk8ListGet?, chunk8ListToList]
  | c :: rest, 0, r, hr => by
    simp only [chunk8ListGet?, chunk8ListToList, Nat.mul_zero, Nat.zero_add]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> first | rfl | omega
  | c :: rest, q + 1, r, hr => by
    change chunk8ListGet? rest q r = (c.v0 :: c.v1 :: c.v2 :: c.v3 :: c.v4 :: c.v5 :: c.v6 :: c.v7 :: chunk8ListToList rest)[8 * (q + 1) + r]?
    have hEq : 8 * (q + 1) + r = (8 * q + r) + 8 := by omega
    rw [hEq, chunk8ListGet?_eq rest q r hr]
    rfl

private theorem chunk8ListGet?_idx {α : Type} (cs : List (Chunk8 α)) (i : Nat) :
    chunk8ListGet? cs (Nat.shiftRight i 3) (Nat.land i 7) = (chunk8ListToList cs)[i]? := by
  have hS : Nat.shiftRight i 3 = i / 8 := by simp [Nat.shiftRight_eq_div_pow]
  have hL : Nat.land i 7 = i % 8 := Nat.and_two_pow_sub_one_eq_mod i 3
  rw [hS, hL, chunk8ListGet?_eq cs (i / 8) (i % 8) (Nat.mod_lt i (by decide)), Nat.div_add_mod]

private theorem chunk8List_getElem?_toList {α : Type} (dflt : α) :
    ∀ (cs : List (Chunk8 α)) (q r : Nat), r < 8 →
      (match cs[q]? with | some c => c.get r | none => dflt) = (chunk8ListToList cs).getD (8 * q + r) dflt
  | [], _, _, _ => by simp [chunk8ListToList]
  | c :: rest, 0, r, hr => by
    simp only [List.getElem?_cons_zero, chunk8ListToList, Nat.mul_zero, Nat.zero_add]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> first | rfl | omega
  | c :: rest, q + 1, r, hr => by
    simp only [List.getElem?_cons_succ, chunk8ListToList]
    have hEq : 8 * (q + 1) + r = (8 * q + r) + 8 := by omega
    rw [hEq, chunk8List_getElem?_toList dflt rest q r hr]
    rfl

inductive Front8 (α R : Type) where
  | c0 (r : R)
  | c1 (a0 : α) (r : R)
  | c2 (a0 a1 : α) (r : R)
  | c3 (a0 a1 a2 : α) (r : R)
  | c4 (a0 a1 a2 a3 : α) (r : R)
  | c5 (a0 a1 a2 a3 a4 : α) (r : R)
  | c6 (a0 a1 a2 a3 a4 a5 : α) (r : R)
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (r : R)

@[expose] def chunkEnv1Push {α : Type} (e : Front8 α (List (Chunk8 α))) (v : α) : Front8 α (List (Chunk8 α)) :=
  match e with
  | .c0 r => .c1 v r
  | .c1 a0 r => .c2 v a0 r
  | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r
  | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r
  | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (⟨v, a0, a1, a2, a3, a4, a5, a6⟩ :: r)

@[expose] def chunkEnv1Get? {α : Type} (e : Front8 α (List (Chunk8 α))) (i : Nat) : Option α :=
  match e with
  | .c0 r => chunk8ListGet? r (Nat.shiftRight i 3) (Nat.land i 7)
  | .c1 a0 r => match i with
    | 0 => some a0 | j + 1 => chunk8ListGet? r (Nat.shiftRight j 3) (Nat.land j 7)
  | .c2 a0 a1 r => match Nat.blt i 2 with
    | true => match i with | 0 => some a0 | _ => some a1
    | false => let j := Nat.sub i 2; chunk8ListGet? r (Nat.shiftRight j 3) (Nat.land j 7)
  | .c3 a0 a1 a2 r => match Nat.blt i 3 with
    | true => match i with | 0 => some a0 | k + 1 => match k with | 0 => some a1 | _ => some a2
    | false => let j := Nat.sub i 3; chunk8ListGet? r (Nat.shiftRight j 3) (Nat.land j 7)
  | .c4 a0 a1 a2 a3 r => match Nat.blt i 4 with
    | true => match i with | 0 => some a0 | k + 1 => match k with | 0 => some a1 | k + 1 => match k with | 0 => some a2 | _ => some a3
    | false => let j := Nat.sub i 4; chunk8ListGet? r (Nat.shiftRight j 3) (Nat.land j 7)
  | .c5 a0 a1 a2 a3 a4 r => match Nat.blt i 5 with
    | true => match i with | 0 => some a0 | k + 1 => match k with | 0 => some a1 | k + 1 => match k with | 0 => some a2 | k + 1 => match k with | 0 => some a3 | _ => some a4
    | false => let j := Nat.sub i 5; chunk8ListGet? r (Nat.shiftRight j 3) (Nat.land j 7)
  | .c6 a0 a1 a2 a3 a4 a5 r => match Nat.blt i 6 with
    | true => match i with | 0 => some a0 | k + 1 => match k with | 0 => some a1 | k + 1 => match k with | 0 => some a2 | k + 1 => match k with | 0 => some a3 | k + 1 => match k with | 0 => some a4 | _ => some a5
    | false => let j := Nat.sub i 6; chunk8ListGet? r (Nat.shiftRight j 3) (Nat.land j 7)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match Nat.blt i 7 with
    | true => match i with | 0 => some a0 | k + 1 => match k with | 0 => some a1 | k + 1 => match k with | 0 => some a2 | k + 1 => match k with | 0 => some a3 | k + 1 => match k with | 0 => some a4 | k + 1 => match k with | 0 => some a5 | _ => some a6
    | false => let j := Nat.sub i 7; chunk8ListGet? r (Nat.shiftRight j 3) (Nat.land j 7)

@[expose] def Front8.toListWith {α R : Type} (restToList : R → List α) : Front8 α R → List α
  | .c0 r => restToList r
  | .c1 a0 r => a0 :: restToList r
  | .c2 a0 a1 r => a0 :: a1 :: restToList r
  | .c3 a0 a1 a2 r => a0 :: a1 :: a2 :: restToList r
  | .c4 a0 a1 a2 a3 r => a0 :: a1 :: a2 :: a3 :: restToList r
  | .c5 a0 a1 a2 a3 a4 r => a0 :: a1 :: a2 :: a3 :: a4 :: restToList r
  | .c6 a0 a1 a2 a3 a4 a5 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: restToList r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: restToList r

private theorem chunkEnv1Push_toList {α : Type} (e : Front8 α (List (Chunk8 α))) (v : α) :
    (chunkEnv1Push e v).toListWith chunk8ListToList = v :: e.toListWith chunk8ListToList := by
  cases e <;> rfl

private theorem chunkEnv1Get?_eq {α : Type} (e : Front8 α (List (Chunk8 α))) (i : Nat) :
    chunkEnv1Get? e i = (e.toListWith chunk8ListToList)[i]? := by
  cases e <;> dsimp only [chunkEnv1Get?, Front8.toListWith]
  · exact chunk8ListGet?_idx _ i
  · rcases i with _ | j <;> first | rfl | exact chunk8ListGet?_idx _ j
  · rcases i with _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 2, nat_sub_add_right j 2]; exact chunk8ListGet?_idx _ j)
  · rcases i with _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 3, nat_sub_add_right j 3]; exact chunk8ListGet?_idx _ j)
  · rcases i with _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 4, nat_sub_add_right j 4]; exact chunk8ListGet?_idx _ j)
  · rcases i with _ | _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 5, nat_sub_add_right j 5]; exact chunk8ListGet?_idx _ j)
  · rcases i with _ | _ | _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 6, nat_sub_add_right j 6]; exact chunk8ListGet?_idx _ j)
  · rcases i with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 7, nat_sub_add_right j 7]; exact chunk8ListGet?_idx _ j)

@[expose] def chunk8ListGet2D {α : Type} (dflt : α) : List (Chunk8 (Chunk8 α)) → Nat → Nat → Nat → α
  | [], _, _, _ => dflt
  | c :: _, 0, r1, r0 => (c.get r1).get r0
  | _ :: rest, q + 1, r1, r0 => chunk8ListGet2D dflt rest q r1 r0

private theorem chunk8ListGet2D_eq {α : Type} (dflt : α) :
    ∀ (cs : List (Chunk8 (Chunk8 α))) (q r1 r0 : Nat),
      chunk8ListGet2D dflt cs q r1 r0 = match chunk8ListGet? cs q r1 with | some c => c.get r0 | none => dflt
  | [], _, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, q + 1, r1, r0 => chunk8ListGet2D_eq dflt rest q r1 r0

@[expose] def chunkEnv1Get2D {α : Type} (dflt : α) (r : Front8 (Chunk8 α) (List (Chunk8 (Chunk8 α)))) (q r0 : Nat) : α :=
  match r with
  | .c0 cs => chunk8ListGet2D dflt cs (Nat.shiftRight q 3) (Nat.land q 7) r0
  | .c1 a0 cs => match q with
    | 0 => a0.get r0 | j + 1 => chunk8ListGet2D dflt cs (Nat.shiftRight j 3) (Nat.land j 7) r0
  | .c2 a0 a1 cs => match q with
    | 0 => a0.get r0 | 1 => a1.get r0 | j + 2 => chunk8ListGet2D dflt cs (Nat.shiftRight j 3) (Nat.land j 7) r0
  | .c3 a0 a1 a2 cs => match q with
    | 0 => a0.get r0 | 1 => a1.get r0 | 2 => a2.get r0 | j + 3 => chunk8ListGet2D dflt cs (Nat.shiftRight j 3) (Nat.land j 7) r0
  | .c4 a0 a1 a2 a3 cs => match q with
    | 0 => a0.get r0 | 1 => a1.get r0 | 2 => a2.get r0 | 3 => a3.get r0 | j + 4 => chunk8ListGet2D dflt cs (Nat.shiftRight j 3) (Nat.land j 7) r0
  | .c5 a0 a1 a2 a3 a4 cs => match q with
    | 0 => a0.get r0 | 1 => a1.get r0 | 2 => a2.get r0 | 3 => a3.get r0 | 4 => a4.get r0 | j + 5 => chunk8ListGet2D dflt cs (Nat.shiftRight j 3) (Nat.land j 7) r0
  | .c6 a0 a1 a2 a3 a4 a5 cs => match q with
    | 0 => a0.get r0 | 1 => a1.get r0 | 2 => a2.get r0 | 3 => a3.get r0 | 4 => a4.get r0 | 5 => a5.get r0 | j + 6 => chunk8ListGet2D dflt cs (Nat.shiftRight j 3) (Nat.land j 7) r0
  | .c7 a0 a1 a2 a3 a4 a5 a6 cs => match q with
    | 0 => a0.get r0 | 1 => a1.get r0 | 2 => a2.get r0 | 3 => a3.get r0 | 4 => a4.get r0 | 5 => a5.get r0 | 6 => a6.get r0 | j + 7 => chunk8ListGet2D dflt cs (Nat.shiftRight j 3) (Nat.land j 7) r0

private theorem chunkEnv1Get2D_eq {α : Type} (dflt : α) (r : Front8 (Chunk8 α) (List (Chunk8 (Chunk8 α)))) (q r0 : Nat) :
    chunkEnv1Get2D dflt r q r0 = match chunkEnv1Get? r q with | some c => c.get r0 | none => dflt := by
  cases r <;> dsimp only [chunkEnv1Get2D, chunkEnv1Get?]
  · exact chunk8ListGet2D_eq dflt _ _ _ r0
  · rcases q with _ | j <;> first | rfl | exact chunk8ListGet2D_eq dflt _ _ _ r0
  · rcases q with _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 2, nat_sub_add_right j 2]; exact chunk8ListGet2D_eq dflt _ _ _ r0)
  · rcases q with _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 3, nat_sub_add_right j 3]; exact chunk8ListGet2D_eq dflt _ _ _ r0)
  · rcases q with _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 4, nat_sub_add_right j 4]; exact chunk8ListGet2D_eq dflt _ _ _ r0)
  · rcases q with _ | _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 5, nat_sub_add_right j 5]; exact chunk8ListGet2D_eq dflt _ _ _ r0)
  · rcases q with _ | _ | _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 6, nat_sub_add_right j 6]; exact chunk8ListGet2D_eq dflt _ _ _ r0)
  · rcases q with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | (rw [nat_blt_add_right_false j 7, nat_sub_add_right j 7]; exact chunk8ListGet2D_eq dflt _ _ _ r0)

@[expose] def chunkEnv1GetD {α : Type} (dflt : α) (r : Front8 (Chunk8 α) (List (Chunk8 (Chunk8 α)))) (j : Nat) : α :=
  match j with
  | 0 => chunkEnv1Get2D dflt r 0 0
  | m + 1 => chunkEnv1Get2D dflt r (Nat.shiftRight (Nat.succ m) 3) (Nat.land (Nat.succ m) 7)

private theorem chunkEnv1GetD_eq {α : Type} (dflt : α) (r : Front8 (Chunk8 α) (List (Chunk8 (Chunk8 α)))) (j : Nat) :
    chunkEnv1GetD dflt r j = (chunk8ListToList (r.toListWith chunk8ListToList)).getD j dflt := by
  have hMain : chunkEnv1GetD dflt r j = match chunkEnv1Get? r (Nat.shiftRight j 3) with | some c => c.get (Nat.land j 7) | none => dflt := by
    cases j with
    | zero => exact chunkEnv1Get2D_eq dflt r 0 0
    | succ m => exact chunkEnv1Get2D_eq dflt r (Nat.shiftRight (Nat.succ m) 3) (Nat.land (Nat.succ m) 7)
  rw [hMain]
  have hS : Nat.shiftRight j 3 = j / 8 := by simp [Nat.shiftRight_eq_div_pow]
  have hL : Nat.land j 7 = j % 8 := Nat.and_two_pow_sub_one_eq_mod j 3
  rw [chunkEnv1Get?_eq, hS, hL]
  have h := chunk8List_getElem?_toList dflt (r.toListWith chunk8ListToList) (j / 8) (j % 8) (Nat.mod_lt j (by decide))
  rw [Nat.div_add_mod] at h; exact h

@[expose] def ChunkEnv (α : Type) : Type := Front8 α (Front8 (Chunk8 α) (List (Chunk8 (Chunk8 α))))

@[expose] def ChunkEnv.empty {α : Type} : ChunkEnv α := Front8.c0 (Front8.c0 [])

@[expose] def ChunkEnv.push {α : Type} (e : ChunkEnv α) (v : α) : ChunkEnv α :=
  match e with
  | .c0 r => .c1 v r
  | .c1 a0 r => .c2 v a0 r
  | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r
  | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r
  | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (chunkEnv1Push r ⟨v, a0, a1, a2, a3, a4, a5, a6⟩)

@[expose] def ChunkEnv.pushList {α : Type} (e : ChunkEnv α) : List α → ChunkEnv α
  | [] => e
  | v :: vs => pushList (e.push v) vs

@[expose] def ChunkEnv.ofArgs {α : Type} (args : List α) : ChunkEnv α :=
  ChunkEnv.empty.pushList args

@[expose] def ChunkEnv.getD {α : Type} (e : ChunkEnv α) (i : Nat) (dflt : α) : α :=
  match e with
  | .c0 r => chunkEnv1GetD dflt r i
  | .c1 a0 r => match i with | 0 => a0 | j + 1 => chunkEnv1GetD dflt r j
  | .c2 a0 a1 r => match i with | 0 => a0 | 1 => a1 | j + 2 => chunkEnv1GetD dflt r j
  | .c3 a0 a1 a2 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | j + 3 => chunkEnv1GetD dflt r j
  | .c4 a0 a1 a2 a3 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | j + 4 => chunkEnv1GetD dflt r j
  | .c5 a0 a1 a2 a3 a4 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | j + 5 => chunkEnv1GetD dflt r j
  | .c6 a0 a1 a2 a3 a4 a5 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | j + 6 => chunkEnv1GetD dflt r j
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | j + 7 => chunkEnv1GetD dflt r j

private def ChunkEnv.toList {α : Type} (e : ChunkEnv α) : List α :=
  Front8.toListWith (fun r => chunk8ListToList (Front8.toListWith chunk8ListToList r)) e

private def ChunkEnv.Equiv {α : Type} (e : ChunkEnv α) (senv : List α) : Prop :=
  e.toList = senv

private theorem ChunkEnv.equiv_empty {α : Type} : ChunkEnv.Equiv (ChunkEnv.empty : ChunkEnv α) [] := rfl

private theorem ChunkEnv.equiv_push {α : Type} {e : ChunkEnv α} {senv : List α} (h : e.Equiv senv) (v : α) :
    (e.push v).Equiv (v :: senv) := by
  subst h
  cases e with
  | c7 _ _ _ _ _ _ _ r =>
    change chunk8ListToList ((chunkEnv1Push r _).toListWith chunk8ListToList) = _
    rw [chunkEnv1Push_toList]; rfl
  | _ => rfl

private theorem ChunkEnv.equiv_pushList {α : Type} : ∀ {e : ChunkEnv α} {senv : List α} (vs : List α),
    e.Equiv senv → (e.pushList vs).Equiv (vs.reverse ++ senv)
  | _, _, [], h => by simpa [pushList] using h
  | e, senv, v :: vs, h => by simpa [pushList, List.reverse_cons, List.append_assoc] using equiv_pushList vs (equiv_push h v)

private theorem ChunkEnv.equiv_ofArgs {α : Type} (args : List α) :
    (ChunkEnv.ofArgs args).Equiv args.reverse := by
  simpa [ofArgs] using equiv_pushList args (equiv_empty (α := α))

private theorem ChunkEnv.equiv_getD {α : Type} {e : ChunkEnv α} {senv : List α} (h : e.Equiv senv) (i : Nat) (dflt : α) :
    e.getD i dflt = senv.getD i dflt := by
  subst h
  cases e <;> dsimp only [ChunkEnv.getD, ChunkEnv.toList, Front8.toListWith]
  · exact chunkEnv1GetD_eq dflt _ i
  · rcases i with _ | j <;> first | rfl | exact chunkEnv1GetD_eq dflt _ j
  · rcases i with _ | _ | j <;> first | rfl | exact chunkEnv1GetD_eq dflt _ j
  · rcases i with _ | _ | _ | j <;> first | rfl | exact chunkEnv1GetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | j <;> first | rfl | exact chunkEnv1GetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | j <;> first | rfl | exact chunkEnv1GetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact chunkEnv1GetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact chunkEnv1GetD_eq dflt _ j

@[expose] def forceTrie {α β : Type} (t : NatTrie α) (k : NatTrie α → β) : β :=
  match t with
  | .empty => k .empty
  | .node a l r => k (.node a l r)

private theorem forceTrie_eq {α β : Type} (t : NatTrie α) (k : NatTrie α → β) :
    forceTrie t k = k t := by cases t <;> rfl

@[expose] def forceNat {β : Type} (n : Nat) (k : Nat → β) : β :=
  match n with | 0 => k 0 | m + 1 => k (Nat.succ m)

private theorem forceNat_eq {β : Type} (n : Nat) (k : Nat → β) : forceNat n k = k n := by
  cases n <;> rfl

@[expose] def forceBv {w : Nat} {β : Type} (x : BitVec w) (k : BitVec w → β) : β :=
  match x with
  | ⟨⟨0, h⟩⟩ => k ⟨⟨0, h⟩⟩
  | ⟨⟨m + 1, h⟩⟩ => k ⟨⟨Nat.succ m, h⟩⟩

private theorem forceBv_eq {w : Nat} {β : Type} (x : BitVec w) (k : BitVec w → β) :
    forceBv x k = k x := by
  rcases x with ⟨⟨_ | _, _⟩⟩ <;> rfl

@[expose] def mkTrieNodeR {α : Type} (v : Option α) (l' : NatTrie α) : NatTrie α → NatTrie α
  | .empty => .node v l' .empty
  | .node rv rl rr => .node v l' (.node rv rl rr)

@[expose] def mkTrieNodeL {α : Type} (v : Option α) (r' : NatTrie α) : NatTrie α → NatTrie α
  | .empty => mkTrieNodeR v .empty r'
  | .node lv ll lr => mkTrieNodeR v (.node lv ll lr) r'

@[expose] def forceNatTrieDeepD {α : Type} : NatTrie α → NatTrie α
  | .empty => .empty
  | .node v lo hi => mkTrieNodeL v (forceNatTrieDeepD hi) (forceNatTrieDeepD lo)

private theorem mkTrieNodeR_eq {α : Type} (v : Option α) (l r : NatTrie α) :
    mkTrieNodeR v l r = .node v l r := by cases r <;> rfl

private theorem mkTrieNodeL_eq {α : Type} (v : Option α) (r l : NatTrie α) :
    mkTrieNodeL v r l = .node v l r := by cases l <;> exact mkTrieNodeR_eq v _ r

private theorem forceNatTrieDeepD_eq {α : Type} (t : NatTrie α) : forceNatTrieDeepD t = t := by
  induction t with
  | empty => rfl
  | node v lo hi ihlo ihhi => dsimp only [forceNatTrieDeepD]; rw [mkTrieNodeL_eq, ihlo, ihhi]

@[expose] def natTrieGetD {α : Type} : NatTrie α → Nat → Option α
  | .empty, _ => none
  | .node v lo hi, k =>
    match k with
    | 0 => v
    | k' + 1 =>
      match Nat.beq (Nat.land k' 1) 0 with
      | true =>
        match Nat.shiftRight k' 1 with
        | 0 => match lo with | .empty => none | .node v' _ _ => v'
        | m + 1 => natTrieGetD lo (Nat.succ m)
      | false =>
        match Nat.shiftRight k' 1 with
        | 0 => match hi with | .empty => none | .node v' _ _ => v'
        | m + 1 => natTrieGetD hi (Nat.succ m)

private theorem natTrieGetD_eq {α : Type} : ∀ (t : NatTrie α) (k : Nat), natTrieGetD t k = t.get? k
  | .empty, _ => rfl
  | .node v lo hi, 0 => rfl
  | .node v lo hi, k' + 1 => by
    have hBeq : Nat.beq (k' + 1) 0 = false := rfl
    have hSub : Nat.sub (k' + 1) 1 = k' := Nat.add_sub_cancel k' 1
    dsimp only [natTrieGetD, NatTrie.get?]
    rw [hBeq, hSub]; dsimp only
    cases Nat.beq (Nat.land k' 1) 0 with
    | true =>
      cases hS : Nat.shiftRight k' 1 with
      | zero => cases lo <;> rfl
      | succ m => exact natTrieGetD_eq lo (Nat.succ m)
    | false =>
      cases hS : Nat.shiftRight k' 1 with
      | zero => cases hi <;> rfl
      | succ m => exact natTrieGetD_eq hi (Nat.succ m)

@[expose] def natTrieSetAuxD {α : Type} : Nat → NatTrie α → Nat → Option α → NatTrie α
  | 0, t, _, _ => t
  | fuel + 1, t, k, v =>
    match k with
    | 0 =>
      match t with
      | .empty => match v with | none => .empty | some x => .node (some x) .empty .empty
      | .node _ lo hi => .node v lo hi
    | k' + 1 =>
      match t with
      | .empty =>
        match v with
        | none => .empty
        | some _ =>
          match Nat.beq (Nat.land k' 1) 0 with
          | true =>
            match Nat.shiftRight k' 1 with
            | 0 => mkTrieNodeL none .empty (natTrieSetAuxD fuel .empty 0 v)
            | m + 1 => mkTrieNodeL none .empty (natTrieSetAuxD fuel .empty (Nat.succ m) v)
          | false =>
            match Nat.shiftRight k' 1 with
            | 0 => mkTrieNodeR none .empty (natTrieSetAuxD fuel .empty 0 v)
            | m + 1 => mkTrieNodeR none .empty (natTrieSetAuxD fuel .empty (Nat.succ m) v)
      | .node cur lo hi =>
        match Nat.beq (Nat.land k' 1) 0 with
        | true =>
          match Nat.shiftRight k' 1 with
          | 0 => mkTrieNodeL cur hi (natTrieSetAuxD fuel lo 0 v)
          | m + 1 => mkTrieNodeL cur hi (natTrieSetAuxD fuel lo (Nat.succ m) v)
        | false =>
          match Nat.shiftRight k' 1 with
          | 0 => mkTrieNodeR cur lo (natTrieSetAuxD fuel hi 0 v)
          | m + 1 => mkTrieNodeR cur lo (natTrieSetAuxD fuel hi (Nat.succ m) v)

private theorem natTrieSetAuxD_eq {α : Type} :
    ∀ (fuel : Nat) (t : NatTrie α) (k : Nat) (v : Option α),
      natTrieSetAuxD fuel t k v = NatTrie.setAux fuel t k v
  | 0, _, _, _ => rfl
  | fuel + 1, t, 0, v => by
    dsimp only [natTrieSetAuxD, NatTrie.setAux]
    cases t with
    | empty => cases v <;> rfl
    | node _ _ _ => rfl
  | fuel + 1, t, k' + 1, v => by
    have hBeq : Nat.beq (k' + 1) 0 = false := rfl
    have hSub : Nat.sub (k' + 1) 1 = k' := Nat.add_sub_cancel k' 1
    dsimp only [natTrieSetAuxD, NatTrie.setAux]
    rw [hBeq, hSub]; dsimp only
    cases t with
    | empty =>
      cases v with
      | none => rfl
      | some x =>
        cases Nat.beq (Nat.land k' 1) 0 <;>
          (cases hS : Nat.shiftRight k' 1 <;>
            simp only [mkTrieNodeL_eq, mkTrieNodeR_eq, natTrieSetAuxD_eq fuel])
    | node cur lo hi =>
      cases Nat.beq (Nat.land k' 1) 0 <;>
        (cases hS : Nat.shiftRight k' 1 <;>
          simp only [mkTrieNodeL_eq, mkTrieNodeR_eq, natTrieSetAuxD_eq fuel])

@[expose] def natTrieSetD {α : Type} (t : NatTrie α) (k : Nat) (v : Option α) : NatTrie α :=
  natTrieSetAuxD (Nat.add k 1) t k v

private theorem natTrieSetD_eq {α : Type} (t : NatTrie α) (k : Nat) (v : Option α) :
    natTrieSetD t k v = t.set k v :=
  natTrieSetAuxD_eq (Nat.add k 1) t k v

@[expose] def mkChunkEnv0 {α : Type} : Front8 (Chunk8 α) (List (Chunk8 (Chunk8 α))) → ChunkEnv α
  | .c0 r => .c0 (.c0 r)
  | .c1 a0 r => .c0 (.c1 a0 r)
  | .c2 a0 a1 r => .c0 (.c2 a0 a1 r)
  | .c3 a0 a1 a2 r => .c0 (.c3 a0 a1 a2 r)
  | .c4 a0 a1 a2 a3 r => .c0 (.c4 a0 a1 a2 a3 r)
  | .c5 a0 a1 a2 a3 a4 r => .c0 (.c5 a0 a1 a2 a3 a4 r)
  | .c6 a0 a1 a2 a3 a4 a5 r => .c0 (.c6 a0 a1 a2 a3 a4 a5 r)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem mkChunkEnv0_eq {α : Type} (r : Front8 (Chunk8 α) (List (Chunk8 (Chunk8 α)))) :
    mkChunkEnv0 r = .c0 r := by cases r <;> rfl

@[expose] def chunkEnvPushD {α : Type} (e : ChunkEnv α) (v : α) : ChunkEnv α :=
  match e with
  | .c0 r => .c1 v r
  | .c1 a0 r => .c2 v a0 r
  | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r
  | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r
  | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => mkChunkEnv0 (chunkEnv1Push r ⟨v, a0, a1, a2, a3, a4, a5, a6⟩)

private theorem chunkEnvPushD_eq {α : Type} (e : ChunkEnv α) (v : α) :
    chunkEnvPushD e v = e.push v := by
  cases e with
  | c7 _ _ _ _ _ _ _ r => exact mkChunkEnv0_eq _
  | _ => rfl

@[expose] def chunkEnvPushListD {α : Type} : List α → ChunkEnv α → ChunkEnv α
  | [], acc => acc
  | v :: rest, acc =>
    match chunkEnvPushD acc v with
    | .c0 r => chunkEnvPushListD rest (.c0 r)
    | .c1 a0 r => chunkEnvPushListD rest (.c1 a0 r)
    | .c2 a0 a1 r => chunkEnvPushListD rest (.c2 a0 a1 r)
    | .c3 a0 a1 a2 r => chunkEnvPushListD rest (.c3 a0 a1 a2 r)
    | .c4 a0 a1 a2 a3 r => chunkEnvPushListD rest (.c4 a0 a1 a2 a3 r)
    | .c5 a0 a1 a2 a3 a4 r => chunkEnvPushListD rest (.c5 a0 a1 a2 a3 a4 r)
    | .c6 a0 a1 a2 a3 a4 a5 r => chunkEnvPushListD rest (.c6 a0 a1 a2 a3 a4 a5 r)
    | .c7 a0 a1 a2 a3 a4 a5 a6 r => chunkEnvPushListD rest (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem chunkEnvPushListD_eq {α : Type} (vs : List α) (acc : ChunkEnv α) :
    chunkEnvPushListD vs acc = acc.pushList vs := by
  induction vs generalizing acc with
  | nil => rfl
  | cons v rest ih =>
    dsimp only [chunkEnvPushListD, ChunkEnv.pushList]
    rw [chunkEnvPushD_eq]
    cases acc.push v <;> exact ih _

@[expose] def chunkEnvOfArgsD {α : Type} (args : List α) : ChunkEnv α :=
  chunkEnvPushListD args ChunkEnv.empty

private theorem chunkEnvOfArgsD_eq {α : Type} (args : List α) :
    chunkEnvOfArgsD args = ChunkEnv.ofArgs args :=
  chunkEnvPushListD_eq args ChunkEnv.empty

@[expose] def forceListSpineD {α : Type} : List α → List α
  | [] => []
  | x :: rest => match forceListSpineD rest with | [] => [x] | y :: ys => x :: y :: ys

private theorem forceListSpineD_eq {α : Type} (xs : List α) : forceListSpineD xs = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => dsimp only [forceListSpineD]; rw [ih]; cases rest <;> rfl

@[expose] def forceFront8ListD {α : Type} : Front8 α (List (Chunk8 α)) → Front8 α (List (Chunk8 α))
  | .c0 r => match forceListSpineD r with | [] => .c0 [] | y :: ys => .c0 (y :: ys)
  | .c1 a0 r => match forceListSpineD r with | [] => .c1 a0 [] | y :: ys => .c1 a0 (y :: ys)
  | .c2 a0 a1 r => match forceListSpineD r with | [] => .c2 a0 a1 [] | y :: ys => .c2 a0 a1 (y :: ys)
  | .c3 a0 a1 a2 r => match forceListSpineD r with | [] => .c3 a0 a1 a2 [] | y :: ys => .c3 a0 a1 a2 (y :: ys)
  | .c4 a0 a1 a2 a3 r => match forceListSpineD r with | [] => .c4 a0 a1 a2 a3 [] | y :: ys => .c4 a0 a1 a2 a3 (y :: ys)
  | .c5 a0 a1 a2 a3 a4 r => match forceListSpineD r with | [] => .c5 a0 a1 a2 a3 a4 [] | y :: ys => .c5 a0 a1 a2 a3 a4 (y :: ys)
  | .c6 a0 a1 a2 a3 a4 a5 r => match forceListSpineD r with | [] => .c6 a0 a1 a2 a3 a4 a5 [] | y :: ys => .c6 a0 a1 a2 a3 a4 a5 (y :: ys)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match forceListSpineD r with | [] => .c7 a0 a1 a2 a3 a4 a5 a6 [] | y :: ys => .c7 a0 a1 a2 a3 a4 a5 a6 (y :: ys)

private theorem forceFront8ListD_eq {α : Type} (f : Front8 α (List (Chunk8 α))) :
    forceFront8ListD f = f := by
  cases f with
  | c0 r | c1 _ r | c2 _ _ r | c3 _ _ _ r | c4 _ _ _ _ r | c5 _ _ _ _ _ r | c6 _ _ _ _ _ _ r | c7 _ _ _ _ _ _ _ r =>
    dsimp only [forceFront8ListD]; rw [forceListSpineD_eq]; cases r <;> rfl

@[expose] def mkChunkEnvWith {α : Type} (e : ChunkEnv α) :
    Front8 (Chunk8 α) (List (Chunk8 (Chunk8 α))) → ChunkEnv α
  | .c0 r => match e with | .c0 _ => .c0 (.c0 r) | .c1 a0 _ => .c1 a0 (.c0 r) | .c2 a0 a1 _ => .c2 a0 a1 (.c0 r) | .c3 a0 a1 a2 _ => .c3 a0 a1 a2 (.c0 r) | .c4 a0 a1 a2 a3 _ => .c4 a0 a1 a2 a3 (.c0 r) | .c5 a0 a1 a2 a3 a4 _ => .c5 a0 a1 a2 a3 a4 (.c0 r) | .c6 a0 a1 a2 a3 a4 a5 _ => .c6 a0 a1 a2 a3 a4 a5 (.c0 r) | .c7 a0 a1 a2 a3 a4 a5 a6 _ => .c7 a0 a1 a2 a3 a4 a5 a6 (.c0 r)
  | .c1 b0 r => match e with | .c0 _ => .c0 (.c1 b0 r) | .c1 a0 _ => .c1 a0 (.c1 b0 r) | .c2 a0 a1 _ => .c2 a0 a1 (.c1 b0 r) | .c3 a0 a1 a2 _ => .c3 a0 a1 a2 (.c1 b0 r) | .c4 a0 a1 a2 a3 _ => .c4 a0 a1 a2 a3 (.c1 b0 r) | .c5 a0 a1 a2 a3 a4 _ => .c5 a0 a1 a2 a3 a4 (.c1 b0 r) | .c6 a0 a1 a2 a3 a4 a5 _ => .c6 a0 a1 a2 a3 a4 a5 (.c1 b0 r) | .c7 a0 a1 a2 a3 a4 a5 a6 _ => .c7 a0 a1 a2 a3 a4 a5 a6 (.c1 b0 r)
  | .c2 b0 b1 r => match e with | .c0 _ => .c0 (.c2 b0 b1 r) | .c1 a0 _ => .c1 a0 (.c2 b0 b1 r) | .c2 a0 a1 _ => .c2 a0 a1 (.c2 b0 b1 r) | .c3 a0 a1 a2 _ => .c3 a0 a1 a2 (.c2 b0 b1 r) | .c4 a0 a1 a2 a3 _ => .c4 a0 a1 a2 a3 (.c2 b0 b1 r) | .c5 a0 a1 a2 a3 a4 _ => .c5 a0 a1 a2 a3 a4 (.c2 b0 b1 r) | .c6 a0 a1 a2 a3 a4 a5 _ => .c6 a0 a1 a2 a3 a4 a5 (.c2 b0 b1 r) | .c7 a0 a1 a2 a3 a4 a5 a6 _ => .c7 a0 a1 a2 a3 a4 a5 a6 (.c2 b0 b1 r)
  | .c3 b0 b1 b2 r => match e with | .c0 _ => .c0 (.c3 b0 b1 b2 r) | .c1 a0 _ => .c1 a0 (.c3 b0 b1 b2 r) | .c2 a0 a1 _ => .c2 a0 a1 (.c3 b0 b1 b2 r) | .c3 a0 a1 a2 _ => .c3 a0 a1 a2 (.c3 b0 b1 b2 r) | .c4 a0 a1 a2 a3 _ => .c4 a0 a1 a2 a3 (.c3 b0 b1 b2 r) | .c5 a0 a1 a2 a3 a4 _ => .c5 a0 a1 a2 a3 a4 (.c3 b0 b1 b2 r) | .c6 a0 a1 a2 a3 a4 a5 _ => .c6 a0 a1 a2 a3 a4 a5 (.c3 b0 b1 b2 r) | .c7 a0 a1 a2 a3 a4 a5 a6 _ => .c7 a0 a1 a2 a3 a4 a5 a6 (.c3 b0 b1 b2 r)
  | .c4 b0 b1 b2 b3 r => match e with | .c0 _ => .c0 (.c4 b0 b1 b2 b3 r) | .c1 a0 _ => .c1 a0 (.c4 b0 b1 b2 b3 r) | .c2 a0 a1 _ => .c2 a0 a1 (.c4 b0 b1 b2 b3 r) | .c3 a0 a1 a2 _ => .c3 a0 a1 a2 (.c4 b0 b1 b2 b3 r) | .c4 a0 a1 a2 a3 _ => .c4 a0 a1 a2 a3 (.c4 b0 b1 b2 b3 r) | .c5 a0 a1 a2 a3 a4 _ => .c5 a0 a1 a2 a3 a4 (.c4 b0 b1 b2 b3 r) | .c6 a0 a1 a2 a3 a4 a5 _ => .c6 a0 a1 a2 a3 a4 a5 (.c4 b0 b1 b2 b3 r) | .c7 a0 a1 a2 a3 a4 a5 a6 _ => .c7 a0 a1 a2 a3 a4 a5 a6 (.c4 b0 b1 b2 b3 r)
  | .c5 b0 b1 b2 b3 b4 r => match e with | .c0 _ => .c0 (.c5 b0 b1 b2 b3 b4 r) | .c1 a0 _ => .c1 a0 (.c5 b0 b1 b2 b3 b4 r) | .c2 a0 a1 _ => .c2 a0 a1 (.c5 b0 b1 b2 b3 b4 r) | .c3 a0 a1 a2 _ => .c3 a0 a1 a2 (.c5 b0 b1 b2 b3 b4 r) | .c4 a0 a1 a2 a3 _ => .c4 a0 a1 a2 a3 (.c5 b0 b1 b2 b3 b4 r) | .c5 a0 a1 a2 a3 a4 _ => .c5 a0 a1 a2 a3 a4 (.c5 b0 b1 b2 b3 b4 r) | .c6 a0 a1 a2 a3 a4 a5 _ => .c6 a0 a1 a2 a3 a4 a5 (.c5 b0 b1 b2 b3 b4 r) | .c7 a0 a1 a2 a3 a4 a5 a6 _ => .c7 a0 a1 a2 a3 a4 a5 a6 (.c5 b0 b1 b2 b3 b4 r)
  | .c6 b0 b1 b2 b3 b4 b5 r => match e with | .c0 _ => .c0 (.c6 b0 b1 b2 b3 b4 b5 r) | .c1 a0 _ => .c1 a0 (.c6 b0 b1 b2 b3 b4 b5 r) | .c2 a0 a1 _ => .c2 a0 a1 (.c6 b0 b1 b2 b3 b4 b5 r) | .c3 a0 a1 a2 _ => .c3 a0 a1 a2 (.c6 b0 b1 b2 b3 b4 b5 r) | .c4 a0 a1 a2 a3 _ => .c4 a0 a1 a2 a3 (.c6 b0 b1 b2 b3 b4 b5 r) | .c5 a0 a1 a2 a3 a4 _ => .c5 a0 a1 a2 a3 a4 (.c6 b0 b1 b2 b3 b4 b5 r) | .c6 a0 a1 a2 a3 a4 a5 _ => .c6 a0 a1 a2 a3 a4 a5 (.c6 b0 b1 b2 b3 b4 b5 r) | .c7 a0 a1 a2 a3 a4 a5 a6 _ => .c7 a0 a1 a2 a3 a4 a5 a6 (.c6 b0 b1 b2 b3 b4 b5 r)
  | .c7 b0 b1 b2 b3 b4 b5 b6 r => match e with | .c0 _ => .c0 (.c7 b0 b1 b2 b3 b4 b5 b6 r) | .c1 a0 _ => .c1 a0 (.c7 b0 b1 b2 b3 b4 b5 b6 r) | .c2 a0 a1 _ => .c2 a0 a1 (.c7 b0 b1 b2 b3 b4 b5 b6 r) | .c3 a0 a1 a2 _ => .c3 a0 a1 a2 (.c7 b0 b1 b2 b3 b4 b5 b6 r) | .c4 a0 a1 a2 a3 _ => .c4 a0 a1 a2 a3 (.c7 b0 b1 b2 b3 b4 b5 b6 r) | .c5 a0 a1 a2 a3 a4 _ => .c5 a0 a1 a2 a3 a4 (.c7 b0 b1 b2 b3 b4 b5 b6 r) | .c6 a0 a1 a2 a3 a4 a5 _ => .c6 a0 a1 a2 a3 a4 a5 (.c7 b0 b1 b2 b3 b4 b5 b6 r) | .c7 a0 a1 a2 a3 a4 a5 a6 _ => .c7 a0 a1 a2 a3 a4 a5 a6 (.c7 b0 b1 b2 b3 b4 b5 b6 r)

@[expose] def forceChunkEnvD {α : Type} (e : ChunkEnv α) : ChunkEnv α :=
  match e with
  | .c0 r => mkChunkEnvWith (.c0 r) (forceFront8ListD r)
  | .c1 a0 r => mkChunkEnvWith (.c1 a0 r) (forceFront8ListD r)
  | .c2 a0 a1 r => mkChunkEnvWith (.c2 a0 a1 r) (forceFront8ListD r)
  | .c3 a0 a1 a2 r => mkChunkEnvWith (.c3 a0 a1 a2 r) (forceFront8ListD r)
  | .c4 a0 a1 a2 a3 r => mkChunkEnvWith (.c4 a0 a1 a2 a3 r) (forceFront8ListD r)
  | .c5 a0 a1 a2 a3 a4 r => mkChunkEnvWith (.c5 a0 a1 a2 a3 a4 r) (forceFront8ListD r)
  | .c6 a0 a1 a2 a3 a4 a5 r => mkChunkEnvWith (.c6 a0 a1 a2 a3 a4 a5 r) (forceFront8ListD r)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => mkChunkEnvWith (.c7 a0 a1 a2 a3 a4 a5 a6 r) (forceFront8ListD r)

private theorem forceChunkEnvD_eq {α : Type} (e : ChunkEnv α) : forceChunkEnvD e = e := by
  cases e with
  | c0 r => dsimp only [forceChunkEnvD]; rw [forceFront8ListD_eq]; cases r <;> rfl
  | c1 a0 r => dsimp only [forceChunkEnvD]; rw [forceFront8ListD_eq]; cases r <;> rfl
  | c2 a0 a1 r => dsimp only [forceChunkEnvD]; rw [forceFront8ListD_eq]; cases r <;> rfl
  | c3 a0 a1 a2 r => dsimp only [forceChunkEnvD]; rw [forceFront8ListD_eq]; cases r <;> rfl
  | c4 a0 a1 a2 a3 r => dsimp only [forceChunkEnvD]; rw [forceFront8ListD_eq]; cases r <;> rfl
  | c5 a0 a1 a2 a3 a4 r => dsimp only [forceChunkEnvD]; rw [forceFront8ListD_eq]; cases r <;> rfl
  | c6 a0 a1 a2 a3 a4 a5 r => dsimp only [forceChunkEnvD]; rw [forceFront8ListD_eq]; cases r <;> rfl
  | c7 a0 a1 a2 a3 a4 a5 a6 r => dsimp only [forceChunkEnvD]; rw [forceFront8ListD_eq]; cases r <;> rfl

@[expose] def rValListAllLive : List RVal → Bool
  | [] => true
  | v :: rest => match v with | .dead => false | _ => rValListAllLive rest

private theorem rValListAllLive_eq (xs : List RVal) : rValListAllLive xs = xs.all RVal.isLive := by
  induction xs with
  | nil => rfl
  | cons v rest ih =>
    dsimp only [rValListAllLive, List.all_cons]
    cases v <;> simp only [RVal.isLive, Bool.false_and, Bool.true_and, ih]

@[expose] def rValCompatPass (i : Nat) : RVal → Bool | .pass j => Nat.beq i j | _ => false
@[expose] def rValCompatSlotPtr : RVal → Bool | .slotPtr => true | _ => false
@[expose] def rValCompatSampled : RVal → Bool | .sampled => true | _ => false
@[expose] def rValCompatSampledShl1 : RVal → Bool | .sampledShl1 => true | _ => false
@[expose] def rValCompatWbPtr (accIsZero : Bool) (delta : Nat) : RVal → Bool
  | .wbPtr => true
  | .stAddr k => accIsZero && Nat.beq k 0 && Nat.beq delta 0
  | _ => false
@[expose] def rValCompatLdAddr (i : Nat) : RVal → Bool | .ldAddr j => Nat.beq i j | _ => false
@[expose] def rValCompatAcc (delta k1 : Nat) : RVal → Bool | .acc k2 => Nat.beq k1 (Nat.add k2 delta) | _ => false
@[expose] def rValCompatAccShl1 (delta k1 : Nat) : RVal → Bool | .accShl1 k2 => Nat.beq k1 (Nat.add k2 delta) | _ => false
@[expose] def rValCompatStAddr (delta k1 : Nat) : RVal → Bool | .stAddr k2 => Nat.beq k1 (Nat.add k2 delta) | _ => false
@[expose] def rValCompatConst64 (accIsZero : Bool) (delta : Nat) (v1 : BitVec 64) : RVal → Bool
  | .const64 v2 => Nat.beq v1.toNat v2.toNat
  | .acc k => accIsZero && Nat.beq v1.toNat (Nat.mod (Nat.add k delta) 18446744073709551616)
  | .accShl1 k => accIsZero && Nat.beq v1.toNat (Nat.mod (Nat.mul 2 (Nat.add k delta)) 18446744073709551616)
  | _ => false
@[expose] def rValCompatConst32 (v1 : BitVec 32) : RVal → Bool | .const32 v2 => Nat.beq v1.toNat v2.toNat | _ => false
@[expose] def rValCompatB8 (i : Nat) : RVal → Bool | .b8 j => Nat.beq i j | _ => false
@[expose] def rValCompatB64 (i : Nat) : RVal → Bool | .b64 j => Nat.beq i j | _ => false
@[expose] def rValCompatB32 (i : Nat) : RVal → Bool | .b32 j => Nat.beq i j | _ => false
@[expose] def rValCompatBShr4 (i : Nat) : RVal → Bool | .bShr4 j => Nat.beq i j | _ => false
@[expose] def rValCompatBShr4_64 (i : Nat) : RVal → Bool | .bShr4_64 j => Nat.beq i j | _ => false
@[expose] def rValCompatBShl4 (i : Nat) : RVal → Bool | .bShl4 j => Nat.beq i j | _ => false
@[expose] def rValCompatC32 (c1 : Nat) : RVal → Bool | .c32 c2 => Nat.beq c1 c2 | _ => false
@[expose] def rValCompatC64 (c1 : Nat) : RVal → Bool | .c64 c2 => Nat.beq c1 c2 | _ => false
@[expose] def rValCompatC16 (c1 : Nat) : RVal → Bool | .c16 c2 => Nat.beq c1 c2 | _ => false
@[expose] def rValCompatCSub (c1 : Nat) (k1 : BitVec 32) : RVal → Bool | .cSub c2 k2 => Nat.beq c1 c2 && Nat.beq k1.toNat k2.toNat | _ => false
@[expose] def rValCompatCEq (c1 : Nat) (k1 : BitVec 32) : RVal → Bool | .cEq c2 k2 => Nat.beq c1 c2 && Nat.beq k1.toNat k2.toNat | _ => false
@[expose] def rValCompatCNe (c1 : Nat) (k1 : BitVec 32) : RVal → Bool | .cNe c2 k2 => Nat.beq c1 c2 && Nat.beq k1.toNat k2.toNat | _ => false
@[expose] def rValCompatCUge3328 (c1 : Nat) : RVal → Bool | .cUge3328 c2 => Nat.beq c1 c2 | _ => false
@[expose] def rValCompatCLt (c1 : Nat) : RVal → Bool | .cLt c2 => Nat.beq c1 c2 | _ => false
@[expose] def rValCompatCGe (c1 : Nat) : RVal → Bool | .cGe c2 => Nat.beq c1 c2 | _ => false

@[expose] def rValCompatFast (accIsZero : Bool) (delta : Nat) (a e : RVal) : Bool :=
  match a with
  | .pass i => rValCompatPass i e
  | .slotPtr => rValCompatSlotPtr e
  | .sampled => rValCompatSampled e
  | .sampledShl1 => rValCompatSampledShl1 e
  | .wbPtr => rValCompatWbPtr accIsZero delta e
  | .ldAddr i => rValCompatLdAddr i e
  | .acc k1 => rValCompatAcc delta k1 e
  | .accShl1 k1 => rValCompatAccShl1 delta k1 e
  | .stAddr k1 => rValCompatStAddr delta k1 e
  | .const64 v1 => rValCompatConst64 accIsZero delta v1 e
  | .const32 v1 => rValCompatConst32 v1 e
  | .b8 i => rValCompatB8 i e
  | .b64 i => rValCompatB64 i e
  | .b32 i => rValCompatB32 i e
  | .bShr4 i => rValCompatBShr4 i e
  | .bShr4_64 i => rValCompatBShr4_64 i e
  | .bShl4 i => rValCompatBShl4 i e
  | .c32 c1 => rValCompatC32 c1 e
  | .c64 c1 => rValCompatC64 c1 e
  | .c16 c1 => rValCompatC16 c1 e
  | .cSub c1 k1 => rValCompatCSub c1 k1 e
  | .cEq c1 k1 => rValCompatCEq c1 k1 e
  | .cNe c1 k1 => rValCompatCNe c1 k1 e
  | .cUge3328 c1 => rValCompatCUge3328 c1 e
  | .cLt c1 => rValCompatCLt c1 e
  | .cGe c1 => rValCompatCGe c1 e
  | .dead => false

@[expose] def rArgsCompatEnv (accIsZero : Bool) (delta : Nat) (env : ChunkEnv RVal) :
    List VarId → List RVal → Bool
  | [], [] => true
  | i :: is, e :: es => rValCompatFast accIsZero delta (env.getD i .dead) e && rArgsCompatEnv accIsZero delta env is es
  | _, _ => false

private theorem rValCompatFast_eq (accIsZero : Bool) (delta : Nat) (a e : RVal) :
    rValCompatFast accIsZero delta a e = rValCompat accIsZero delta a e := by
  have hNatBeqF : ∀ {x y : Nat}, x ≠ y → Nat.beq x y = false := fun {x y} hNe => by
    cases h : Nat.beq x y with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hNe
  have hB64 : ∀ (v : BitVec 64) (n : Nat),
      Nat.beq v.toNat (n % 18446744073709551616) = decide (v = BitVec.ofNat 64 n) := fun v n => by
    by_cases h : v = BitVec.ofNat 64 n
    · subst h; simp [BitVec.toNat_ofNat]
    · have hNe : v.toNat ≠ n % 18446744073709551616 := fun heq => h (BitVec.eq_of_toNat_eq (by simpa [BitVec.toNat_ofNat] using heq))
      simp [h, hNatBeqF hNe]
  have hD0 : Nat.beq delta 0 = decide (delta = 0) := by
    by_cases h : delta = 0
    · subst h; rfl
    · simp [h, hNatBeqF h]
  have hNatAdd : ∀ x y : Nat, Nat.add x y = x + y := fun _ _ => rfl
  cases a with
  | const64 v =>
    cases e with
    | acc k =>
      simp only [rValCompatFast, rValCompatConst64, rValCompat, RVal.isLive, RVal.shiftAcc, BEq.beq, RVal.beq,
        Bool.true_and, Bool.false_or]
      exact congrArg (accIsZero && ·) (hB64 v (k + delta))
    | accShl1 k =>
      simp only [rValCompatFast, rValCompatConst64, rValCompat, RVal.isLive, RVal.shiftAcc, BEq.beq, RVal.beq,
        Bool.true_and, Bool.false_or]
      exact congrArg (accIsZero && ·) (hB64 v (2 * (k + delta)))
    | _ =>
      simp only [rValCompatFast, rValCompatConst64, rValCompat, RVal.isLive, RVal.shiftAcc, BEq.beq, RVal.beq,
        Bool.true_and, Bool.and_false, Bool.or_false]
  | wbPtr =>
    cases e with
    | stAddr k =>
      cases k <;> simp [rValCompatFast, rValCompatWbPtr, rValCompat, RVal.isLive, RVal.shiftAcc, BEq.beq, RVal.beq, hD0]
    | _ =>
      simp only [rValCompatFast, rValCompatWbPtr, rValCompat, RVal.isLive, RVal.shiftAcc, BEq.beq, RVal.beq,
        Bool.true_and, Bool.and_false, Bool.or_false]
  | _ =>
    cases e <;> simp only [rValCompatFast, rValCompatPass, rValCompatSlotPtr, rValCompatSampled, rValCompatSampledShl1,
      rValCompatLdAddr, rValCompatAcc, rValCompatAccShl1, rValCompatStAddr, rValCompatConst32,
      rValCompatB8, rValCompatB64, rValCompatB32, rValCompatBShr4, rValCompatBShr4_64, rValCompatBShl4,
      rValCompatC32, rValCompatC64, rValCompatC16, rValCompatCSub, rValCompatCEq, rValCompatCNe,
      rValCompatCUge3328, rValCompatCLt, rValCompatCGe, rValCompat, RVal.isLive, RVal.shiftAcc, BEq.beq, RVal.beq,
      hNatAdd, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false]

private theorem rArgsCompatEnv_eq (accIsZero : Bool) (delta : Nat) (env : ChunkEnv RVal) :
    ∀ (argIdxs : List VarId) (expected : List RVal),
      rArgsCompatEnv accIsZero delta env argIdxs expected =
        rArgsCompat accIsZero delta (argIdxs.map fun i => env.getD i .dead) expected
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | i :: is, e :: es => by
      change (rValCompatFast accIsZero delta (env.getD i .dead) e && rArgsCompatEnv accIsZero delta env is es) =
        (rValCompat accIsZero delta (env.getD i .dead) e && rArgsCompat accIsZero delta (is.map fun i => env.getD i .dead) es)
      rw [rValCompatFast_eq, rArgsCompatEnv_eq]

@[expose] def simRejZext32_64 (accIsZero : Bool) : RVal → Option RVal
  | .const32 c =>
    match accIsZero with
    | true => match Nat.beq c.toNat 1 with | true => some (.acc 1) | false => some (.const64 (c.zeroExtend 64))
    | false => some (.const64 (c.zeroExtend 64))
  | .c32 c => some (.c64 c)
  | .bShr4 idx => some (.bShr4_64 idx)
  | _ => none

@[expose] def simRejTrunc64_32 : RVal → Option RVal
  | .b64 idx => some (.b32 idx)
  | .c64 c => some (.c32 c)
  | .bShr4_64 idx => some (.bShr4 idx)
  | _ => none

@[expose] def simRejBoolNot : RVal → Option RVal
  | .cGe c => some (.cLt c)
  | .cLt c => some (.cGe c)
  | .cEq c k => some (.cNe c k)
  | _ => none

@[expose] def simRejPure1 (accIsZero : Bool) (op : CorePureOp) (v : RVal) : Option RVal :=
  match op with
  | .zext .w8 .w64 => match v with | .b8 idx => some (.b64 idx) | _ => none
  | .zext .w32 .w64 => simRejZext32_64 accIsZero v
  | .trunc .w64 .w32 => simRejTrunc64_32 v
  | .trunc .w64 .w16 => match v with | .c64 c => some (.c16 c) | _ => none
  | .boolNot => simRejBoolNot v
  | _ => none

@[expose] def simRejInsertBits (v1 v2 : RVal) : Option RVal :=
  match v1 with
  | .b32 bi =>
    match v2 with
    | .b32 bj =>
      match Nat.beq bj (Nat.add bi 1) with
      | true =>
        match Nat.beq (Nat.mod bi 3) 0 with
        | true =>
          match Nat.blt bi 24 with
          | true =>
            match Nat.mul 2 (Nat.div bi 3) with
            | 0 => some (.c32 0)
            | m + 1 => some (.c32 (Nat.succ m))
          | false => none
        | false => none
      | false => none
    | _ => none
  | _ => none

@[expose] def simRejAdd64Ld (off : Nat) : RVal → Option RVal
  | .const64 c =>
    match Nat.mod (Nat.add off c.toNat) 18446744073709551616 with
    | 0 => some (.ldAddr 0)
    | m + 1 => match Nat.blt (Nat.succ m) 24 with | true => some (.ldAddr (Nat.succ m)) | false => none
  | _ => none

@[expose] def simRejAdd64Const (c : BitVec 64) : RVal → Option RVal
  | .ldAddr off =>
    match Nat.mod (Nat.add off c.toNat) 18446744073709551616 with
    | 0 => some (.ldAddr 0)
    | m + 1 => match Nat.blt (Nat.succ m) 24 with | true => some (.ldAddr (Nat.succ m)) | false => none
  | .acc k =>
    match Nat.blt c.toNat 32 with
    | true =>
      match Nat.add k c.toNat with
      | 0 => some (.acc 0)
      | m + 1 => some (.acc (Nat.succ m))
    | false => none
  | _ => none

@[expose] def simRejAdd64Acc (k : Nat) : RVal → Option RVal
  | .const64 c =>
    match Nat.blt c.toNat 32 with
    | true =>
      match Nat.add k c.toNat with
      | 0 => some (.acc 0)
      | m + 1 => some (.acc (Nat.succ m))
    | false => none
  | _ => none

@[expose] def simRejAdd64 (v1 v2 : RVal) : Option RVal :=
  match v1 with
  | .ldAddr off => simRejAdd64Ld off v2
  | .const64 c => simRejAdd64Const c v2
  | .slotPtr => match v2 with | .sampledShl1 => some .wbPtr | _ => none
  | .sampledShl1 => match v2 with | .slotPtr => some .wbPtr | _ => none
  | .wbPtr => match v2 with | .accShl1 k => some (.stAddr k) | _ => none
  | .accShl1 k => match v2 with | .wbPtr => some (.stAddr k) | _ => none
  | .acc k => simRejAdd64Acc k v2
  | _ => none

@[expose] def simRejShl64 (v1 v2 : RVal) : Option RVal :=
  match v1 with
  | .sampled => match v2 with | .const64 c => (match Nat.beq c.toNat 1 with | true => some .sampledShl1 | false => none) | _ => none
  | .acc k => match v2 with | .const64 c => (match Nat.beq c.toNat 1 with | true => some (.accShl1 k) | false => none) | _ => none
  | _ => none

@[expose] def simRejOr64Const (accIsZero : Bool) (a : BitVec 64) : RVal → Option RVal
  | .const64 b =>
    match accIsZero with
    | true =>
      match Nat.beq a.toNat 0 with
      | true => match Nat.beq b.toNat 0 with | true => some (.acc 0) | false => some (.const64 (a ||| b))
      | false => some (.const64 (a ||| b))
    | false => some (.const64 (a ||| b))
  | x =>
    match Nat.beq a.toNat 0 with
    | true => match x.isW64 with | true => some x | false => none
    | false => none

@[expose] def simRejOr64 (accIsZero : Bool) (v1 v2 : RVal) : Option RVal :=
  match v1 with
  | .const64 a => simRejOr64Const accIsZero a v2
  | x =>
    match v2 with
    | .const64 b => match Nat.beq b.toNat 0 with | true => (match x.isW64 with | true => some x | false => none) | false => none
    | _ => none

@[expose] def simRejLshr32 (v1 v2 : RVal) : Option RVal :=
  match v1 with
  | .b32 idx => match v2 with | .const32 c => (match Nat.beq c.toNat 4 with | true => some (.bShr4 idx) | false => none) | _ => none
  | _ => none

@[expose] def simRejShl32 (v1 v2 : RVal) : Option RVal :=
  match v1 with
  | .b32 idx => match v2 with | .const32 c => (match Nat.beq c.toNat 4 with | true => some (.bShl4 idx) | false => none) | _ => none
  | _ => none

@[expose] def simRejOr32Pair (bi bj : Nat) : Option RVal :=
  match Nat.beq bj (Nat.add bi 1) with
  | true =>
    match Nat.beq (Nat.mod bi 3) 1 with
    | true =>
      match Nat.blt bi 24 with
      | true =>
        match Nat.add (Nat.mul 2 (Nat.div bi 3)) 1 with
        | 0 => some (.c32 0)
        | m + 1 => some (.c32 (Nat.succ m))
      | false => none
    | false => none
  | false => none

@[expose] def simRejOr32 (v1 v2 : RVal) : Option RVal :=
  match v1 with
  | .bShr4 bi => match v2 with | .bShl4 bj => simRejOr32Pair bi bj | _ => none
  | .bShl4 bj => match v2 with | .bShr4 bi => simRejOr32Pair bi bj | _ => none
  | _ => none

@[expose] def simRejSub32 (v1 v2 : RVal) : Option RVal :=
  match v1 with
  | .c32 c => match v2 with | .const32 k => some (.cSub c k) | _ => none
  | _ => none

@[expose] def simRejCmpEq32 (v1 v2 : RVal) : Option RVal :=
  match v1 with
  | .cSub c k => match v2 with | .const32 z => (match Nat.beq z.toNat 0 with | true => some (.cEq c k) | false => some .dead) | _ => some .dead
  | .const32 z => match v2 with | .cSub c k => (match Nat.beq z.toNat 0 with | true => some (.cEq c k) | false => some .dead) | _ => some .dead
  | _ => some .dead

@[expose] def simRejCmpUge32 (v1 v2 : RVal) : Option RVal :=
  match v1 with
  | .c32 c =>
    match v2 with
    | .const32 k =>
      match Nat.beq k.toNat 3329 with
      | true => some (.cGe c)
      | false => match Nat.beq k.toNat 3328 with | true => some (.cUge3328 c) | false => some .dead
    | _ => none
  | _ => none

@[expose] def simRejBoolAnd (v1 v2 : RVal) : Option RVal :=
  match v1 with
  | .cUge3328 c1 =>
    match v2 with
    | .cNe c2 k => match Nat.beq c1 c2 with | true => (match Nat.beq k.toNat 3328 with | true => some (.cGe c1) | false => none) | false => none
    | _ => none
  | .cNe c2 k =>
    match v2 with
    | .cUge3328 c1 => match Nat.beq c1 c2 with | true => (match Nat.beq k.toNat 3328 with | true => some (.cGe c1) | false => none) | false => none
    | _ => none
  | _ => none

@[expose] def simRejPure2 (accIsZero : Bool) (op : CorePureOp) (v1 v2 : RVal) : Option RVal :=
  match op with
  | .insertBits .w32 8 4 => simRejInsertBits v1 v2
  | .bin .add .w64 => simRejAdd64 v1 v2
  | .bin .shl .w64 => simRejShl64 v1 v2
  | .bin .or .w64 => simRejOr64 accIsZero v1 v2
  | .bin .lshr .w32 => simRejLshr32 v1 v2
  | .bin .shl .w32 => simRejShl32 v1 v2
  | .bin .or .w32 => simRejOr32 v1 v2
  | .bin .sub .w32 => simRejSub32 v1 v2
  | .cmp .eq .w32 => simRejCmpEq32 v1 v2
  | .cmp .uge .w32 => simRejCmpUge32 v1 v2
  | .boolAnd => simRejBoolAnd v1 v2
  | _ => none

@[expose] def simRejPureFast (accIsZero : Bool) (op : CorePureOp) (argIdxs : List VarId) (env : ChunkEnv RVal) :
    Option RVal :=
  match argIdxs with
  | [] =>
    match op with
    | .const .w64 v => some (.const64 v)
    | .const .w32 v => some (.const32 v)
    | _ => none
  | [i] => simRejPure1 accIsZero op (env.getD i .dead)
  | [i, j] =>
    match op with
    | .cmp .slt .w32 | .ovf .subS .w32 => some .dead
    | _ => simRejPure2 accIsZero op (env.getD i .dead) (env.getD j .dead)
  | _ => none

private theorem nat_blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  by_cases h : a < b
  · simp [h, show Nat.blt a b = true from Nat.ble_eq.mpr h]
  · simp [h]; cases hb : Nat.blt a b with
    | false => rfl
    | true => have := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hb); omega

private theorem simRejPure1_eq (accIsZero : Bool) (op : CorePureOp) (v : RVal) :
    simRejPure1 accIsZero op v = simRejPure accIsZero op [v] := by
  have hBv32 : ∀ (x : BitVec 32), Nat.beq x.toNat 1 = (x == 1#32) := fun x => rfl
  cases op with
  | zext w1 w2 =>
    cases w1 with
    | w8 => cases w2 with | w64 => cases v <;> rfl | _ => rfl
    | w32 =>
      cases w2 with
      | w64 =>
        cases v with
        | const32 c => cases accIsZero <;> cases h : Nat.beq c.toNat 1 <;> simp [simRejPure1, simRejZext32_64, simRejPure, ← hBv32, h]
        | c32 _ | bShr4 _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | trunc w1 w2 =>
    cases w1 with
    | w64 =>
      cases w2 with
      | w32 => cases v <;> rfl
      | w16 => cases v <;> rfl
      | _ => rfl
    | _ => rfl
  | boolNot => cases v <;> rfl
  | const w _ => cases w <;> rfl
  | insertBits _ _ _ | bin _ _ | cmp _ _ | ovf _ _ =>
    unfold simRejPure1 simRejPure; split <;> first | rfl | simp_all
  | _ => cases v <;> rfl

private theorem nat_match_succ_c32 (n : Nat) :
    (match n with | 0 => some (RVal.c32 0) | m + 1 => some (RVal.c32 (Nat.succ m))) = some (.c32 n) := by
  cases n <;> rfl

private theorem nat_match_succ_acc (n : Nat) :
    (match n with | 0 => some (RVal.acc 0) | m + 1 => some (RVal.acc (Nat.succ m))) = some (.acc n) := by
  cases n <;> rfl

private theorem nat_match_succ_ldAddr (n : Nat) :
    (match n with
      | 0 => some (RVal.ldAddr 0)
      | m + 1 => match Nat.blt (Nat.succ m) 24 with | true => some (.ldAddr (Nat.succ m)) | false => none) =
      if decide (n < 24) = true then some (.ldAddr n) else none := by
  cases n with
  | zero => rfl
  | succ m =>
    dsimp only; rw [nat_blt_eq_decide]
    cases decide (m + 1 < 24) <;> rfl

private theorem simRejPure2_eq (accIsZero : Bool) (op : CorePureOp) (v1 v2 : RVal)
    (hNotSlt : op ≠ .cmp .slt .w32) (hNotSubS : op ≠ .ovf .subS .w32) :
    simRejPure2 accIsZero op v1 v2 = simRejPure accIsZero op [v1, v2] := by
  have hBvAdd : ∀ (off : Nat) (c : BitVec 64),
      Nat.mod (Nat.add off c.toNat) 18446744073709551616 = (BitVec.ofNat 64 off + c).toNat := fun off c => by
    change (off + c.toNat) % 2 ^ 64 = (BitVec.ofNat 64 off + c).toNat
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; exact (Nat.mod_add_mod off (2 ^ 64) c.toNat).symm
  have hBv32 : ∀ (v : BitVec 32) (n : Nat), n < 2 ^ 32 →
      Nat.beq v.toNat n = (v == BitVec.ofNat 32 n) := fun v n hn => by
    change Nat.beq v.toNat n = (v.toNat == (BitVec.ofNat 32 n).toNat)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; rfl
  have hBv64 : ∀ (v : BitVec 64) (n : Nat), n < 2 ^ 64 →
      Nat.beq v.toNat n = (v == BitVec.ofNat 64 n) := fun v n hn => by
    change Nat.beq v.toNat n = (v.toNat == (BitVec.ofNat 64 n).toNat)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; rfl
  have hMatchIte : ∀ {α : Type} (b : Bool) (t f : α),
      (match b with | true => t | false => f) = (if b = true then t else f) := fun b _ _ => by cases b <;> rfl
  cases op with
  | insertBits w lo width =>
    cases w with
    | w32 =>
      by_cases hlo : lo = 8
      · subst hlo; by_cases hwd : width = 4
        · subst hwd
          cases v1 with
          | b32 bi =>
            cases v2 with
            | b32 bj =>
              unfold simRejPure2 simRejInsertBits simRejPure; dsimp only
              by_cases ha : bj = bi + 1
              · subst ha
                have h1 : Nat.beq (bi + 1) (Nat.add bi 1) = true := Nat.beq_refl _
                rw [h1]; dsimp only
                by_cases hb : bi % 3 = 0
                · have h2 : Nat.beq (Nat.mod bi 3) 0 = true := by change (bi % 3 == 0) = true; simp [hb]
                  rw [h2, nat_blt_eq_decide]; dsimp only
                  by_cases hc : bi < 24
                  · simp only [beq_self_eq_true, hb, hc, decide_true, Bool.and_true, ↓reduceIte]
                    exact nat_match_succ_c32 _
                  · simp only [beq_self_eq_true, hb, hc, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                · have h2 : Nat.beq (Nat.mod bi 3) 0 = false := by change (bi % 3 == 0) = false; simp [hb]
                  have h2' : (bi % 3 == 0) = false := beq_false_of_ne hb
                  rw [h2]; simp only [beq_self_eq_true, h2', Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              · have h1 : Nat.beq bj (Nat.add bi 1) = false := by change (bj == bi + 1) = false; simp [ha]
                have h1' : (bj == bi + 1) = false := beq_false_of_ne ha
                rw [h1]; simp only [h1', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            | _ => rfl
          | _ => rfl
        · simp [simRejPure2, simRejPure, hwd]
      · simp [simRejPure2, simRejPure, hlo]
    | _ => rfl
  | bin bop w =>
    cases bop with
    | add =>
      cases w with
      | w64 =>
        cases v1 with
        | ldAddr off =>
          cases v2 with
          | const64 c =>
            dsimp only [simRejPure2, simRejAdd64, simRejAdd64Ld, simRejPure]
            rw [hBvAdd, nat_match_succ_ldAddr]; simp
          | _ => rfl
        | const64 c =>
          cases v2 with
          | ldAddr off =>
            dsimp only [simRejPure2, simRejAdd64, simRejAdd64Const, simRejPure]
            rw [hBvAdd, nat_match_succ_ldAddr]; simp
          | acc k =>
            dsimp only [simRejPure2, simRejAdd64, simRejAdd64Const, simRejPure]
            rw [nat_blt_eq_decide, hMatchIte]; simp only [nat_match_succ_acc]; simp
          | _ => rfl
        | slotPtr => cases v2 <;> rfl
        | sampledShl1 => cases v2 <;> rfl
        | wbPtr => cases v2 <;> rfl
        | accShl1 _ => cases v2 <;> rfl
        | acc k =>
          cases v2 with
          | const64 c =>
            dsimp only [simRejPure2, simRejAdd64, simRejAdd64Acc, simRejPure]
            rw [nat_blt_eq_decide, hMatchIte]; simp only [nat_match_succ_acc]; simp
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | sub =>
      cases w with
      | w32 => cases v1 with | c32 _ => cases v2 <;> rfl | _ => rfl
      | _ => rfl
    | or =>
      cases w with
      | w32 =>
        have hOr32 : ∀ bi bj, simRejOr32Pair bi bj =
            if (bj == bi + 1 && bi % 3 == 1 && decide (bi < 24)) = true then some (.c32 (2 * (bi / 3) + 1)) else none := fun bi bj => by
          unfold simRejOr32Pair
          have h1 : Nat.beq bj (Nat.add bi 1) = (bj == bi + 1) := rfl
          have h2 : Nat.beq (Nat.mod bi 3) 1 = (bi % 3 == 1) := rfl
          rw [h1, h2, nat_blt_eq_decide]
          cases (bj == bi + 1) <;> cases (bi % 3 == 1) <;> cases decide (bi < 24) <;> rfl
        cases v1 with
        | bShr4 bi => cases v2 with | bShl4 bj => exact hOr32 bi bj | _ => rfl
        | bShl4 bj => cases v2 with | bShr4 bi => exact hOr32 bi bj | _ => rfl
        | _ => rfl
      | w64 =>
        cases v1 with
        | const64 a =>
          cases v2 with
          | const64 b =>
            dsimp only [simRejPure2, simRejOr64, simRejOr64Const, simRejPure]
            rw [hBv64 a 0 (by decide), hBv64 b 0 (by decide)]
            cases accIsZero <;> cases (a == 0#64) <;> cases (b == 0#64) <;> rfl
          | _ =>
            dsimp only [simRejPure2, simRejOr64, simRejOr64Const, simRejPure]
            rw [hBv64 a 0 (by decide)]
            cases (a == 0#64) <;> cases RVal.isW64 _ <;> rfl
        | _ =>
          cases v2 with
          | const64 b =>
            dsimp only [simRejPure2, simRejOr64, simRejPure]
            rw [hBv64 b 0 (by decide)]
            cases (b == 0#64) <;> cases RVal.isW64 _ <;> rfl
          | _ => rfl
      | _ => rfl
    | shl =>
      cases w with
      | w32 =>
        cases v1 with
        | b32 _ => cases v2 with | const32 c => dsimp only [simRejPure2, simRejShl32, simRejPure]; rw [hBv32 c 4 (by decide), hMatchIte] | _ => rfl
        | _ => rfl
      | w64 =>
        cases v1 with
        | sampled => cases v2 with | const64 c => dsimp only [simRejPure2, simRejShl64, simRejPure]; rw [hBv64 c 1 (by decide), hMatchIte] | _ => rfl
        | acc _ => cases v2 with | const64 c => dsimp only [simRejPure2, simRejShl64, simRejPure]; rw [hBv64 c 1 (by decide), hMatchIte] | _ => rfl
        | _ => rfl
      | _ => rfl
    | lshr =>
      cases w with
      | w32 =>
        cases v1 with
        | b32 _ => cases v2 with | const32 c => dsimp only [simRejPure2, simRejLshr32, simRejPure]; rw [hBv32 c 4 (by decide), hMatchIte] | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => cases w <;> rfl
  | cmp pred w =>
    cases pred with
    | slt => cases w with | w32 => exact absurd rfl hNotSlt | _ => rfl
    | eq =>
      cases w with
      | w32 =>
        cases v1 with
        | cSub _ _ => cases v2 with | const32 z => dsimp only [simRejPure2, simRejCmpEq32, simRejPure]; rw [hBv32 z 0 (by decide), hMatchIte] | _ => rfl
        | const32 z => cases v2 with | cSub _ _ => dsimp only [simRejPure2, simRejCmpEq32, simRejPure]; rw [hBv32 z 0 (by decide), hMatchIte] | _ => rfl
        | _ => rfl
      | _ => rfl
    | uge =>
      cases w with
      | w32 =>
        cases v1 with
        | c32 _ =>
          cases v2 with
          | const32 k =>
            dsimp only [simRejPure2, simRejCmpUge32, simRejPure]
            rw [hBv32 k 3329 (by decide), hBv32 k 3328 (by decide), hMatchIte, hMatchIte]
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => cases w <;> rfl
  | ovf oop w =>
    cases oop with
    | subS => cases w with | w32 => exact absurd rfl hNotSubS | _ => rfl
    | _ => cases w <;> rfl
  | boolAnd =>
    cases v1 with
    | cUge3328 c1 =>
      cases v2 with
      | cNe c2 k =>
        dsimp only [simRejPure2, simRejBoolAnd, simRejPure]
        have h1 : Nat.beq c1 c2 = (c1 == c2) := rfl
        rw [h1, hBv32 k 3328 (by decide)]
        cases (c1 == c2) <;> cases (k == 3328#32) <;> rfl
      | _ => rfl
    | cNe c2 k =>
      cases v2 with
      | cUge3328 c1 =>
        dsimp only [simRejPure2, simRejBoolAnd, simRejPure]
        have h1 : Nat.beq c1 c2 = (c1 == c2) := rfl
        rw [h1, hBv32 k 3328 (by decide)]
        cases (c1 == c2) <;> cases (k == 3328#32) <;> rfl
      | _ => rfl
    | _ => rfl
  | const w _ => cases w <;> rfl
  | zext w1 w2 => cases w1 <;> cases w2 <;> cases v1 <;> rfl
  | trunc w1 w2 => cases w1 <;> cases w2 <;> cases v1 <;> rfl
  | boolNot => cases v1 <;> rfl
  | _ => rfl

private theorem simRejPureFast_eq (accIsZero : Bool) (op : CorePureOp) (argIdxs : List VarId) (env : ChunkEnv RVal) :
    simRejPureFast accIsZero op argIdxs env = simRejPure accIsZero op (argIdxs.map fun i => env.getD i .dead) := by
  rcases argIdxs with _ | ⟨i, _ | ⟨j, _ | ⟨k, ks⟩⟩⟩
  · cases op with
    | const w _ => cases w <;> rfl
    | _ => unfold simRejPureFast simRejPure; split <;> first | rfl | simp_all
  · exact simRejPure1_eq accIsZero op (env.getD i .dead)
  · by_cases hSlt : op = .cmp .slt .w32
    · subst hSlt; rfl
    · by_cases hSubS : op = .ovf .subS .w32
      · subst hSubS; rfl
      · have hEq : simRejPureFast accIsZero op [i, j] env = simRejPure2 accIsZero op (env.getD i .dead) (env.getD j .dead) := by
          unfold simRejPureFast
          cases op with
          | cmp p w => cases p <;> cases w <;> first | rfl | exact absurd rfl hSlt
          | ovf o w => cases o <;> cases w <;> first | rfl | exact absurd rfl hSubS
          | _ => rfl
        rw [hEq]; exact simRejPure2_eq accIsZero op _ _ hSlt hSubS
  · simp only [simRejPureFast, List.map_cons]
    unfold simRejPure; split <;> first | rfl | simp_all

@[expose] def simRejOpsFast (accIsZero : Bool) :
    List Op → ChunkEnv RVal → Option (ChunkEnv RVal × List (RVal × RVal))
  | [], env => some (env, [])
  | op :: rest, env =>
    match op with
    | .pure pOp argIdxs =>
      match simRejPureFast accIsZero pOp argIdxs env with
      | some v =>
        match chunkEnvPushD env v with
        | .c0 r => simRejOpsFast accIsZero rest (.c0 r)
        | .c1 a0 r => simRejOpsFast accIsZero rest (.c1 a0 r)
        | .c2 a0 a1 r => simRejOpsFast accIsZero rest (.c2 a0 a1 r)
        | .c3 a0 a1 a2 r => simRejOpsFast accIsZero rest (.c3 a0 a1 a2 r)
        | .c4 a0 a1 a2 a3 r => simRejOpsFast accIsZero rest (.c4 a0 a1 a2 a3 r)
        | .c5 a0 a1 a2 a3 a4 r => simRejOpsFast accIsZero rest (.c5 a0 a1 a2 a3 a4 r)
        | .c6 a0 a1 a2 a3 a4 a5 r => simRejOpsFast accIsZero rest (.c6 a0 a1 a2 a3 a4 a5 r)
        | .c7 a0 a1 a2 a3 a4 a5 a6 r => simRejOpsFast accIsZero rest (.c7 a0 a1 a2 a3 a4 a5 a6 r)
      | none => none
    | .load .w8 addrIdx =>
      match env.getD addrIdx .dead with
      | .ldAddr i =>
        match Nat.blt i 24 with
        | true =>
          match chunkEnvPushD env (.b8 i) with
          | .c0 r => simRejOpsFast accIsZero rest (.c0 r)
          | .c1 a0 r => simRejOpsFast accIsZero rest (.c1 a0 r)
          | .c2 a0 a1 r => simRejOpsFast accIsZero rest (.c2 a0 a1 r)
          | .c3 a0 a1 a2 r => simRejOpsFast accIsZero rest (.c3 a0 a1 a2 r)
          | .c4 a0 a1 a2 a3 r => simRejOpsFast accIsZero rest (.c4 a0 a1 a2 a3 r)
          | .c5 a0 a1 a2 a3 a4 r => simRejOpsFast accIsZero rest (.c5 a0 a1 a2 a3 a4 r)
          | .c6 a0 a1 a2 a3 a4 a5 r => simRejOpsFast accIsZero rest (.c6 a0 a1 a2 a3 a4 a5 r)
          | .c7 a0 a1 a2 a3 a4 a5 a6 r => simRejOpsFast accIsZero rest (.c7 a0 a1 a2 a3 a4 a5 a6 r)
        | false => none
      | _ => none
    | .store .w16 addrIdx valIdx =>
      match simRejOpsFast accIsZero rest env with
      | some (env', sts) => some (env', (env.getD addrIdx .dead, env.getD valIdx .dead) :: sts)
      | none => none
    | _ => none

@[expose] def checkRejStoresFast (accIsZero : Bool) (pend : Option Nat) (sts : List (RVal × RVal)) : Bool :=
  match pend, sts with
  | none, [] => true
  | some c, [(a, .c16 c')] =>
    Nat.blt c 16 && Nat.beq c c' &&
      (match a with | .stAddr 0 => true | .wbPtr => accIsZero | _ => false)
  | _, _ => false

@[expose] def checkRejNodeFast (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (exitBid : BlockId) (exitEnv : List RVal)
    (node : RejNode) (rest : List RejNode) : Bool :=
  match blkTree.get? node.bid with
  | none => false
  | some blk =>
    match simRejOpsFast node.accIsZero blk.ops (ChunkEnv.ofArgs node.envIn) with
    | none => false
    | some (envOut, sts) =>
      match blk.term with
      | .br tgt argIdxs =>
        let delta := if node.pend.isSome then 1 else 0
        if Nat.beq tgt exitBid then
          Nat.beq node.stage 16 && checkRejStoresFast node.accIsZero node.pend sts &&
            rArgsCompatEnv node.accIsZero delta envOut argIdxs exitEnv
        else
          (checkRejStoresFast node.accIsZero node.pend sts &&
            rest.any fun n' =>
              Nat.beq n'.bid tgt && Nat.beq n'.stage node.stage && n'.pend.isNone &&
              (!n'.accIsZero || (node.accIsZero && node.pend.isNone)) &&
              rArgsCompatEnv node.accIsZero delta envOut argIdxs n'.envIn) ||
          (sts.isEmpty &&
            rest.any fun n' =>
              Nat.beq n'.bid tgt && Nat.beq n'.stage node.stage && optNatBeq n'.pend node.pend &&
              (!n'.accIsZero || node.accIsZero) &&
              rArgsCompatEnv node.accIsZero 0 envOut argIdxs n'.envIn)
      | .condBr cIdx tBid tArgs fBid fArgs =>
        let delta := if node.pend.isSome then 1 else 0
        if !(Nat.blt node.stage 16 && checkRejStoresFast node.accIsZero node.pend sts) then false
        else
          let azAllow (n' : RejNode) : Bool := !n'.accIsZero || (node.accIsZero && node.pend.isNone)
          let checkPair (accBid : BlockId) (accArgs : List VarId) (rejBid : BlockId) (rejArgs : List VarId) : Bool :=
            let accOk := rest.any fun n' =>
              Nat.beq n'.bid accBid && Nat.beq n'.stage (node.stage + 1) && optNatBeq n'.pend (some node.stage) &&
              azAllow n' && rArgsCompatEnv node.accIsZero delta envOut accArgs n'.envIn
            let rejOk :=
              if Nat.beq rejBid exitBid then
                Nat.beq node.stage 15 && rArgsCompatEnv node.accIsZero delta envOut rejArgs exitEnv
              else
                rest.any fun n' =>
                  Nat.beq n'.bid rejBid && Nat.beq n'.stage (node.stage + 1) && n'.pend.isNone &&
                  azAllow n' && rArgsCompatEnv node.accIsZero delta envOut rejArgs n'.envIn
            accOk && rejOk
          match envOut.getD cIdx .dead with
          | .cLt c => Nat.beq c node.stage && checkPair tBid tArgs fBid fArgs
          | .cGe c => Nat.beq c node.stage && checkPair fBid fArgs tBid tArgs
          | _ => false
      | _ => false

@[expose] def checkRejNodesFast (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (exitBid : BlockId) (exitEnv : List RVal) :
    List RejNode → Bool
  | [] => true
  | node :: rest => checkRejNodeFast blkTree exitBid exitEnv node rest && checkRejNodesFast blkTree exitBid exitEnv rest

@[expose] def checkRejNodes (fn : V4Fn) (exitBid : BlockId) (exitEnv : List RVal) (nodes : List RejNode) : Bool :=
  checkRejNodesFast (idxTreeOfList fn.blocks) exitBid exitEnv nodes

private theorem rEnvGet_eq_getD (env : List RVal) (i : Nat) :
    rEnvGet env i = env.getD i .dead := by
  induction env generalizing i with
  | nil => rfl
  | cons v rest ih => cases i with | zero => rfl | succ j => exact ih j

private theorem simRejOpsFast_eq (accIsZero : Bool) :
    ∀ (ops : List Op) {fe : ChunkEnv RVal} {env : List RVal}, ChunkEnv.Equiv fe env →
      match simRejOpsFast accIsZero ops fe, simRejOps accIsZero ops env with
      | none, none => True
      | some (fe', sts1), some (env', sts2) => ChunkEnv.Equiv fe' env' ∧ sts1 = sts2
      | _, _ => False
  | [], _, _, hE => ⟨hE, rfl⟩
  | op :: rest, fe, env, hE => by
      have hGet : ∀ i, fe.getD i .dead = rEnvGet env i := fun i =>
        (ChunkEnv.equiv_getD hE i .dead).trans (rEnvGet_eq_getD env i).symm
      have hMap : ∀ xs : List VarId, xs.map (fun i => fe.getD i .dead) = xs.map (rEnvGet env) := fun xs =>
        List.map_congr_left fun i _ => hGet i
      cases op with
      | pure pOp argIdxs =>
          simp only [simRejOpsFast, simRejOps, simRejPureFast_eq, hMap]
          cases simRejPure accIsZero pOp (argIdxs.map (rEnvGet env)) with
          | none => trivial
          | some v =>
            dsimp only; rw [chunkEnvPushD_eq]
            cases hP : fe.push v <;>
              exact simRejOpsFast_eq accIsZero rest (hP ▸ ChunkEnv.equiv_push hE v)
      | load w addrIdx =>
          cases w with
          | w8 =>
              simp only [simRejOpsFast, simRejOps, hGet]
              cases rEnvGet env addrIdx with
              | ldAddr i =>
                  have hblt : Nat.blt i 24 = decide (i < 24) := nat_blt_eq_decide i 24
                  by_cases h : i < 24
                  · simp only [hblt, h, decide_true, ↓reduceIte]; rw [chunkEnvPushD_eq]
                    cases hP : fe.push (.b8 i) <;>
                      exact simRejOpsFast_eq accIsZero rest (hP ▸ ChunkEnv.equiv_push hE (.b8 i))
                  · simp [hblt, h]
              | _ => trivial
          | _ => trivial
      | store w addrIdx valIdx =>
          cases w with
          | w16 =>
              simp only [simRejOpsFast, simRejOps, hGet]
              have ih := simRejOpsFast_eq accIsZero rest hE
              cases h1 : simRejOpsFast accIsZero rest fe with
              | none =>
                  cases h2 : simRejOps accIsZero rest env with
                  | none => trivial
                  | some _ => simp only [h1, h2] at ih
              | some p1 =>
                  cases h2 : simRejOps accIsZero rest env with
                  | none => simp only [h1, h2] at ih
                  | some p2 => simp only [h1, h2] at ih ⊢; exact ⟨ih.1, congrArg _ ih.2⟩
          | _ => trivial
      | _ => trivial

private theorem checkRejStoresFast_eq (accIsZero : Bool) (pend : Option Nat) (sts : List (RVal × RVal)) :
    checkRejStoresFast accIsZero pend sts = checkRejStores accIsZero pend sts := by
  have hNatBeq : ∀ x y : Nat, Nat.beq x y = decide (x = y) := fun x y => by
    by_cases h : x = y
    · subst h; simp
    · simp only [h, decide_false]; cases hb : Nat.beq x y with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
  cases pend with
  | none => cases sts <;> rfl
  | some c =>
      cases sts with
      | nil => rfl
      | cons p rest =>
          cases rest with
          | cons _ _ => rcases p with ⟨a, v⟩; cases v <;> rfl
          | nil =>
              rcases p with ⟨a, v⟩
              cases v <;> try rfl
              cases a with
              | stAddr k => cases k <;> simp [checkRejStoresFast, checkRejStores, nat_blt_eq_decide, hNatBeq, BEq.beq, RVal.beq]
              | wbPtr => simp [checkRejStoresFast, checkRejStores, nat_blt_eq_decide, hNatBeq, BEq.beq, RVal.beq]
              | _ => simp [checkRejStoresFast, checkRejStores, nat_blt_eq_decide, hNatBeq, BEq.beq, RVal.beq]

private theorem checkRejNodeFast_eq (fn : V4Fn) (exitBid : BlockId) (exitEnv : List RVal)
    (node : RejNode) (rest : List RejNode) :
    checkRejNodeFast (idxTreeOfList fn.blocks) exitBid exitEnv node rest =
      checkRejNode fn exitBid exitEnv node rest := by
  unfold checkRejNodeFast checkRejNode
  rw [get?_idxTreeOfList]
  cases fn.blocks[node.bid]? with
  | none => rfl
  | some blk =>
      dsimp only
      have hSim := simRejOpsFast_eq node.accIsZero blk.ops (ChunkEnv.equiv_ofArgs node.envIn)
      cases h1 : simRejOpsFast node.accIsZero blk.ops (ChunkEnv.ofArgs node.envIn) with
      | none =>
          cases h2 : simRejOps node.accIsZero blk.ops node.envIn.reverse with
          | none => rfl
          | some _ => simp only [h1, h2] at hSim
      | some p1 =>
          cases h2 : simRejOps node.accIsZero blk.ops node.envIn.reverse with
          | none => simp only [h1, h2] at hSim
          | some p2 =>
              simp only [h1, h2] at hSim ⊢
              rcases p1 with ⟨fe', sts1⟩; rcases p2 with ⟨env', sts2⟩
              rcases hSim with ⟨hE', hst⟩; dsimp only at hE' hst; subst hst
              have hGet : ∀ i, fe'.getD i .dead = rEnvGet env' i := fun i =>
                (ChunkEnv.equiv_getD hE' i .dead).trans (rEnvGet_eq_getD env' i).symm
              have hMap : ∀ xs : List VarId, xs.map (fun i => fe'.getD i .dead) = xs.map (rEnvGet env') := fun xs =>
                List.map_congr_left fun i _ => hGet i
              have hNone : ∀ o : Option Nat, o.isNone = (o == none) := fun o => by cases o <;> rfl
              have hNatBeq : ∀ a b : Nat, Nat.beq a b = (a == b) := fun _ _ => rfl
              have hBlt16 : Nat.blt node.stage 16 = decide (node.stage < 16) := by
                by_cases h : node.stage < 16
                · simp [h, show Nat.blt node.stage 16 = true from Nat.ble_eq.mpr h]
                · simp [h]; cases hb : Nat.blt node.stage 16 with | false => rfl | true => have := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hb); omega
              cases blk.term with
              | br tgt argIdxs =>
                  simp only [rArgsCompatEnv_eq, hMap, checkRejStoresFast_eq, optNatBeq_eq_beq, hNone, hNatBeq]
              | condBr cIdx tBid tArgs fBid fArgs =>
                  simp only [rArgsCompatEnv_eq, hGet, checkRejStoresFast_eq, optNatBeq_eq_beq, hNone, hNatBeq, hBlt16]
              | _ => rfl

private theorem checkRejNodesFast_eq (fn : V4Fn) (exitBid : BlockId) (exitEnv : List RVal) :
    ∀ nodes : List RejNode,
      checkRejNodesFast (idxTreeOfList fn.blocks) exitBid exitEnv nodes =
        checkRejNodesSpec fn exitBid exitEnv nodes
  | [] => rfl
  | node :: rest => by
      simp only [checkRejNodesFast, checkRejNodesSpec, checkRejNodeFast_eq, checkRejNodesFast_eq]

/-- Canonical 34-block topological offset order emitted by LLVM for `libcrux_ml_kem` rejection ladders. -/
@[expose] def rejTopoOffs : List Nat :=
  [0, 1, 3, 2, 4, 5, 20, 6, 21, 7, 22, 8, 23, 9, 24, 10, 25, 11, 26, 12, 27, 13, 28,
   14, 29, 15, 30, 16, 31, 17, 32, 18, 19, 33]

@[expose] def expandRejNode (fn : V4Fn) (exitBid : BlockId) (node : RejNode) : List RejNode :=
  match fn.blocks[node.bid]? with
  | none => []
  | some blk =>
    match simRejOps node.accIsZero blk.ops node.envIn.reverse with
    | none => []
    | some (envOut, sts) =>
      let delta := if node.pend.isSome then 1 else 0
      match blk.term with
      | .br tgt argIdxs =>
        if tgt == exitBid then []
        else
          let out := argIdxs.map (rEnvGet envOut)
          if sts.isEmpty && node.pend.isSome then
            [{ bid := tgt, envIn := out, stage := node.stage, pend := node.pend, accIsZero := node.accIsZero }]
          else
            [{ bid := tgt, envIn := out.map (RVal.unshiftAcc delta), stage := node.stage,
               pend := none, accIsZero := false }]
      | .condBr cIdx tBid tArgs fBid fArgs =>
        let tOut := (tArgs.map (rEnvGet envOut)).map (RVal.unshiftAcc delta)
        let fOut := (fArgs.map (rEnvGet envOut)).map (RVal.unshiftAcc delta)
        let az' := node.accIsZero && node.pend.isNone
        let (accBid, accOut, rejBid, rejOut) :=
          match rEnvGet envOut cIdx with | .cLt _ => (tBid, tOut, fBid, fOut) | _ => (fBid, fOut, tBid, tOut)
        let nAcc : RejNode := { bid := accBid, envIn := accOut, stage := node.stage + 1, pend := some node.stage, accIsZero := az' }
        let nRej : RejNode := { bid := rejBid, envIn := rejOut, stage := node.stage + 1, pend := none, accIsZero := az' }
        (if accBid == exitBid then [] else [nAcc]) ++ (if rejBid == exitBid then [] else [nRej])
      | _ => []

@[expose] def buildRejNodesFromOrder (fn : V4Fn) (base exitBid : BlockId)
    (initEnv : List RVal) (topoBids : List BlockId) : List RejNode :=
  let init : RejNode := { bid := base, envIn := initEnv, stage := 0, pend := none, accIsZero := true }
  let step (st : List RejNode × List RejNode) (bid : BlockId) : List RejNode × List RejNode :=
    let (accNodes, known) := st
    match known.find? (fun n => n.bid == bid) with
    | none => st
    | some node =>
      let known' := (expandRejNode fn exitBid node).foldl
        (fun k n' => if k.any (fun x => x.bid == n'.bid) then k else n' :: k) known
      (accNodes ++ [node], known')
  (topoBids.foldl step ([], [init])).1

@[expose] def rejAutoRank (fn : V4Fn) (n : RejNode) : Nat :=
  let sub : Nat :=
    match n.pend with
    | none => 2
    | some _ =>
      match fn.blocks[n.bid]? with
      | some blk =>
        match blk.term with
        | .br _ _ => if blk.ops.any (fun | .store .w16 _ _ => true | _ => false) then 1 else 0
        | _ => 1
      | none => 1
  3 * n.stage + sub

/-- Automatically discover and topologically order all `RejNode`s reachable from `base` before `exitBid`. -/
@[expose] def buildRejNodesAuto (fn : V4Fn) (base exitBid : BlockId)
    (initEnv : List RVal) (fuel : Nat := 64) : List RejNode :=
  let init : RejNode := { bid := base, envIn := initEnv, stage := 0, pend := none, accIsZero := true }
  let rec go : Nat → List RejNode → List (Nat × RejNode) → List RejNode
    | 0, acc, _ => acc.reverse
    | _ + 1, acc, [] => acc.reverse
    | k + 1, acc, hd :: tl =>
      let best := tl.foldl (fun b x => if Nat.blt x.1 b.1 then x else b) hd
      let bestN := best.2
      let qRest := (hd :: tl).filter (fun x => x.2.bid != bestN.bid)
      let seen (bid : BlockId) : Bool :=
        bid == bestN.bid || acc.any (fun x => x.bid == bid) || qRest.any (fun x => x.2.bid == bid)
      let qNext := (expandRejNode fn exitBid bestN).foldl
        (fun wl n' => if seen n'.bid then wl else wl ++ [(rejAutoRank fn n', n')]) qRest
      go k (bestN :: acc) qNext
  go fuel [] [(rejAutoRank fn init, init)]

@[expose] def expandRejNodeFast (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (exitBid : BlockId) (node : RejNode) :
    List RejNode :=
  match blkTree.get? node.bid with
  | none => []
  | some blk =>
    match simRejOpsFast node.accIsZero blk.ops (ChunkEnv.ofArgs node.envIn) with
    | none => []
    | some (envOut, sts) =>
      let delta := if node.pend.isSome then 1 else 0
      match blk.term with
      | .br tgt argIdxs =>
        if Nat.beq tgt exitBid then []
        else
          let out := argIdxs.map fun i => envOut.getD i .dead
          if sts.isEmpty && node.pend.isSome then
            [{ bid := tgt, envIn := out, stage := node.stage, pend := node.pend, accIsZero := node.accIsZero }]
          else
            [{ bid := tgt, envIn := out.map (RVal.unshiftAcc delta), stage := node.stage,
               pend := none, accIsZero := false }]
      | .condBr cIdx tBid tArgs fBid fArgs =>
        let tOut := (tArgs.map fun i => envOut.getD i .dead).map (RVal.unshiftAcc delta)
        let fOut := (fArgs.map fun i => envOut.getD i .dead).map (RVal.unshiftAcc delta)
        let az' := node.accIsZero && node.pend.isNone
        let (accBid, accOut, rejBid, rejOut) :=
          match envOut.getD cIdx .dead with | .cLt _ => (tBid, tOut, fBid, fOut) | _ => (fBid, fOut, tBid, tOut)
        let nAcc : RejNode := { bid := accBid, envIn := accOut, stage := node.stage + 1, pend := some node.stage, accIsZero := az' }
        let nRej : RejNode := { bid := rejBid, envIn := rejOut, stage := node.stage + 1, pend := none, accIsZero := az' }
        (if Nat.beq accBid exitBid then [] else [nAcc]) ++ (if Nat.beq rejBid exitBid then [] else [nRej])
      | _ => []

@[expose] def rejAutoRankFast (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (n : RejNode) : Nat :=
  let sub : Nat :=
    match n.pend with
    | none => 2
    | some _ =>
      match blkTree.get? n.bid with
      | some blk =>
        match blk.term with
        | .br _ _ => if blk.ops.any (fun | .store .w16 _ _ => true | _ => false) then 1 else 0
        | _ => 1
      | none => 1
  3 * n.stage + sub

@[expose] def buildRejNodesAutoFast (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (base exitBid : BlockId)
    (initEnv : List RVal) (fuel : Nat := 64) : List RejNode :=
  let init : RejNode := { bid := base, envIn := initEnv, stage := 0, pend := none, accIsZero := true }
  let rec go : Nat → List RejNode → List (Nat × RejNode) → List RejNode
    | 0, acc, _ => acc.reverse
    | _ + 1, acc, [] => acc.reverse
    | k + 1, acc, hd :: tl =>
      let best := tl.foldl (fun b x => if Nat.blt x.1 b.1 then x else b) hd
      let bestN := best.2
      let qRest := (hd :: tl).filter (fun x => !Nat.beq x.2.bid bestN.bid)
      let seen (bid : BlockId) : Bool :=
        Nat.beq bid bestN.bid || acc.any (fun x => Nat.beq x.bid bid) || qRest.any (fun x => Nat.beq x.2.bid bid)
      let qNext := (expandRejNodeFast blkTree exitBid bestN).foldl
        (fun wl n' => if seen n'.bid then wl else wl ++ [(rejAutoRankFast blkTree n', n')]) qRest
      go k (bestN :: acc) qNext
  go fuel [] [(rejAutoRankFast blkTree init, init)]

@[expose] def checkRejLadder (fn : V4Fn) (base exitBid : BlockId)
    (initEnv exitEnv : List RVal) (fuel : Nat := 64) : Bool :=
  let blkTree := idxTreeOfList fn.blocks
  let nodes := buildRejNodesAutoFast blkTree base exitBid initEnv fuel
  match nodes with
  | n0 :: _ =>
    (n0 == { bid := base, envIn := initEnv, stage := 0, pend := none, accIsZero := true }) &&
    nodes.all (fun n => Nat.ble n.stage 16 && n.envIn.all RVal.isLive) &&
    exitEnv.all RVal.isLive && checkRejNodesFast blkTree exitBid exitEnv nodes
  | [] => false

@[expose] def buildUnshiftArgsD (delta : Nat) (envOut : ChunkEnv RVal) :
    List VarId → Option (List RVal)
  | [] => some []
  | i :: rest =>
    match envOut.getD i .dead with
    | .dead => none
    | .acc n =>
      match delta with
      | 0 => match buildUnshiftArgsD 0 envOut rest with | none => none | some rs => some (.acc n :: rs)
      | d + 1 =>
        match Nat.ble (d + 1) n with
        | false => none
        | true =>
          match Nat.sub n (d + 1) with
          | 0 => match buildUnshiftArgsD (d + 1) envOut rest with | none => none | some rs => some (.acc 0 :: rs)
          | m + 1 => match buildUnshiftArgsD (d + 1) envOut rest with | none => none | some rs => some (.acc (Nat.succ m) :: rs)
    | .accShl1 n =>
      match delta with
      | 0 => match buildUnshiftArgsD 0 envOut rest with | none => none | some rs => some (.accShl1 n :: rs)
      | d + 1 =>
        match Nat.ble (d + 1) n with
        | false => none
        | true =>
          match Nat.sub n (d + 1) with
          | 0 => match buildUnshiftArgsD (d + 1) envOut rest with | none => none | some rs => some (.accShl1 0 :: rs)
          | m + 1 => match buildUnshiftArgsD (d + 1) envOut rest with | none => none | some rs => some (.accShl1 (Nat.succ m) :: rs)
    | .stAddr n =>
      match delta with
      | 0 => match buildUnshiftArgsD 0 envOut rest with | none => none | some rs => some (.stAddr n :: rs)
      | d + 1 =>
        match Nat.ble (d + 1) n with
        | false => none
        | true =>
          match Nat.sub n (d + 1) with
          | 0 => match buildUnshiftArgsD (d + 1) envOut rest with | none => none | some rs => some (.stAddr 0 :: rs)
          | m + 1 => match buildUnshiftArgsD (d + 1) envOut rest with | none => none | some rs => some (.stAddr (Nat.succ m) :: rs)
    | v => match buildUnshiftArgsD delta envOut rest with | none => none | some rs => some (v :: rs)

private theorem nat_beq_sub_add_eq_ble (n d : Nat) : Nat.beq n (n - d + d) = Nat.ble d n := by
  by_cases h : d ≤ n
  · have hEq : n - d + d = n := Nat.sub_add_cancel h
    rw [hEq, Nat.beq_refl]; exact (Nat.ble_eq.mpr h).symm
  · have hNe : n ≠ n - d + d := by omega
    have hBeq : Nat.beq n (n - d + d) = false := by
      cases hb : Nat.beq n (n - d + d) with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) hNe
    have hBle : Nat.ble d n = false := by
      cases hb : Nat.ble d n with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hb) h
    rw [hBeq, hBle]

private theorem unshiftAcc_zero (v : RVal) : v.unshiftAcc 0 = v := by
  cases v <;> simp [RVal.unshiftAcc]

private theorem buildUnshiftArgsD_eq (accIsZero : Bool) (delta : Nat) (envOut : ChunkEnv RVal) :
    ∀ (argIdxs : List VarId),
      buildUnshiftArgsD delta envOut argIdxs =
        if rArgsCompatEnv accIsZero delta envOut argIdxs (argIdxs.map fun i => (envOut.getD i .dead).unshiftAcc delta) then
          some (argIdxs.map fun i => (envOut.getD i .dead).unshiftAcc delta)
        else none
  | [] => rfl
  | i :: rest => by
    have hMatch : ∀ (b : Bool) (xs : List RVal) (w : RVal),
        (match (if b = true then some xs else none) with | none => none | some rs => some (w :: rs)) =
          if b = true then some (w :: xs) else none := fun b _ _ => by cases b <;> rfl
    simp only [List.map_cons, rArgsCompatEnv]
    dsimp only [buildUnshiftArgsD]
    generalize hv : envOut.getD i .dead = v
    cases v with
    | dead => simp only [RVal.unshiftAcc, rValCompatFast, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | acc n =>
      cases delta with
      | zero =>
        have h0 : Nat.beq n (Nat.add n 0) = true := Nat.beq_refl n
        simp only [RVal.unshiftAcc, Nat.sub_zero, rValCompatFast, rValCompatAcc, h0, Bool.true_and]
        rw [buildUnshiftArgsD_eq accIsZero 0 envOut rest, hMatch]; rfl
      | succ d =>
        have hSub : Nat.beq n (Nat.add (n - (d + 1)) (d + 1)) = Nat.ble (d + 1) n := nat_beq_sub_add_eq_ble n (d + 1)
        simp only [RVal.unshiftAcc, rValCompatFast, rValCompatAcc, hSub]
        cases Nat.ble (d + 1) n with
        | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [Bool.true_and]
          rw [buildUnshiftArgsD_eq accIsZero (d + 1) envOut rest]
          have hStep : ∀ (k : Nat) (o : Option (List RVal)),
              (match k with
              | 0 => match o with | none => none | some rs => some (RVal.acc 0 :: rs)
              | m + 1 => match o with | none => none | some rs => some (.acc (Nat.succ m) :: rs)) =
              match o with | none => none | some rs => some (.acc k :: rs) := fun k o => by cases k <;> rfl
          rw [hStep, hMatch]; rfl
    | accShl1 n =>
      cases delta with
      | zero =>
        have h0 : Nat.beq n (Nat.add n 0) = true := Nat.beq_refl n
        simp only [RVal.unshiftAcc, Nat.sub_zero, rValCompatFast, rValCompatAccShl1, h0, Bool.true_and]
        rw [buildUnshiftArgsD_eq accIsZero 0 envOut rest, hMatch]; rfl
      | succ d =>
        have hSub : Nat.beq n (Nat.add (n - (d + 1)) (d + 1)) = Nat.ble (d + 1) n := nat_beq_sub_add_eq_ble n (d + 1)
        simp only [RVal.unshiftAcc, rValCompatFast, rValCompatAccShl1, hSub]
        cases Nat.ble (d + 1) n with
        | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [Bool.true_and]
          rw [buildUnshiftArgsD_eq accIsZero (d + 1) envOut rest]
          have hStep : ∀ (k : Nat) (o : Option (List RVal)),
              (match k with
              | 0 => match o with | none => none | some rs => some (RVal.accShl1 0 :: rs)
              | m + 1 => match o with | none => none | some rs => some (.accShl1 (Nat.succ m) :: rs)) =
              match o with | none => none | some rs => some (.accShl1 k :: rs) := fun k o => by cases k <;> rfl
          rw [hStep, hMatch]; rfl
    | stAddr n =>
      cases delta with
      | zero =>
        have h0 : Nat.beq n (Nat.add n 0) = true := Nat.beq_refl n
        simp only [RVal.unshiftAcc, Nat.sub_zero, rValCompatFast, rValCompatStAddr, h0, Bool.true_and]
        rw [buildUnshiftArgsD_eq accIsZero 0 envOut rest, hMatch]; rfl
      | succ d =>
        have hSub : Nat.beq n (Nat.add (n - (d + 1)) (d + 1)) = Nat.ble (d + 1) n := nat_beq_sub_add_eq_ble n (d + 1)
        simp only [RVal.unshiftAcc, rValCompatFast, rValCompatStAddr, hSub]
        cases Nat.ble (d + 1) n with
        | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [Bool.true_and]
          rw [buildUnshiftArgsD_eq accIsZero (d + 1) envOut rest]
          have hStep : ∀ (k : Nat) (o : Option (List RVal)),
              (match k with
              | 0 => match o with | none => none | some rs => some (RVal.stAddr 0 :: rs)
              | m + 1 => match o with | none => none | some rs => some (.stAddr (Nat.succ m) :: rs)) =
              match o with | none => none | some rs => some (.stAddr k :: rs) := fun k o => by cases k <;> rfl
          rw [hStep, hMatch]; rfl
    | _ =>
      simp only [RVal.unshiftAcc, rValCompatFast, rValCompatPass, rValCompatSlotPtr, rValCompatSampled,
        rValCompatSampledShl1, rValCompatWbPtr, rValCompatLdAddr, rValCompatConst64, rValCompatConst32,
        rValCompatB8, rValCompatB64, rValCompatB32, rValCompatBShr4, rValCompatBShr4_64, rValCompatBShl4,
        rValCompatC32, rValCompatC64, rValCompatC16, rValCompatCSub, rValCompatCEq, rValCompatCNe,
        rValCompatCUge3328, rValCompatCLt, rValCompatCGe, Nat.beq_refl, Bool.true_and]
      rw [buildUnshiftArgsD_eq accIsZero delta envOut rest, hMatch]; rfl

private theorem buildUnshiftArgsD_zero_eq (accIsZero : Bool) (envOut : ChunkEnv RVal) (argIdxs : List VarId) :
    buildUnshiftArgsD 0 envOut argIdxs =
      if rArgsCompatEnv accIsZero 0 envOut argIdxs (argIdxs.map fun i => envOut.getD i .dead) then
        some (argIdxs.map fun i => envOut.getD i .dead)
      else none := by
  have hMap : (argIdxs.map fun i => (envOut.getD i .dead).unshiftAcc 0) = argIdxs.map (fun i => envOut.getD i .dead) :=
    List.map_congr_left fun i _ => unshiftAcc_zero _
  simpa only [hMap] using buildUnshiftArgsD_eq accIsZero 0 envOut argIdxs

/-- Single-pass rank map over `topoBids` rejecting duplicate block IDs. -/
@[expose] def buildRejRankTrie : List BlockId → Nat → NatTrie Nat → Option (NatTrie Nat)
  | [], _, t => some t
  | bid :: rest, i, t =>
    match natTrieGetD t bid with
    | some _ => none
    | none =>
      match natTrieSetD t bid (some i) with
      | .empty => buildRejRankTrie rest (Nat.succ i) .empty
      | .node v lo hi => buildRejRankTrie rest (Nat.succ i) (.node v lo hi)

@[expose] def simRejOpsFromArgs (accIsZero : Bool) (ops : List Op) (args : List RVal) :
    Option (ChunkEnv RVal × List (RVal × RVal)) :=
  match chunkEnvOfArgsD args with
  | .c0 r => simRejOpsFast accIsZero ops (.c0 r)
  | .c1 a0 r => simRejOpsFast accIsZero ops (.c1 a0 r)
  | .c2 a0 a1 r => simRejOpsFast accIsZero ops (.c2 a0 a1 r)
  | .c3 a0 a1 a2 r => simRejOpsFast accIsZero ops (.c3 a0 a1 a2 r)
  | .c4 a0 a1 a2 a3 r => simRejOpsFast accIsZero ops (.c4 a0 a1 a2 a3 r)
  | .c5 a0 a1 a2 a3 a4 r => simRejOpsFast accIsZero ops (.c5 a0 a1 a2 a3 a4 r)
  | .c6 a0 a1 a2 a3 a4 a5 r => simRejOpsFast accIsZero ops (.c6 a0 a1 a2 a3 a4 a5 r)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => simRejOpsFast accIsZero ops (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem simRejOpsFromArgs_eq (accIsZero : Bool) (ops : List Op) (args : List RVal) :
    simRejOpsFromArgs accIsZero ops args = simRejOpsFast accIsZero ops (ChunkEnv.ofArgs args) := by
  unfold simRejOpsFromArgs; rw [chunkEnvOfArgsD_eq]; cases ChunkEnv.ofArgs args <;> rfl

/-- Single-block step for `checkRejTopoFast` (bounded WHNF recursion depth for `by decide`). -/
@[expose] def checkRejTopoStep (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (exitBid : BlockId)
    (exitEnv : List RVal) (rank : NatTrie Nat) (idx : Nat) (known : NatTrie RejNode) (bid : BlockId) :
    Option (NatTrie RejNode) :=
  match natTrieGetD known bid with
  | none => some known
  | some node =>
    match Nat.beq node.bid bid && Nat.ble node.stage 16 && rValListAllLive node.envIn with
    | false => none
    | true =>
      match blkTree.get? bid with
      | none => none
      | some blk =>
        match simRejOpsFromArgs node.accIsZero blk.ops node.envIn with
        | none => none
        | some (envOut, sts) =>
          let delta := match node.pend with | some _ => 1 | none => 0
          match blk.term with
          | .br tgt argIdxs =>
            match Nat.beq tgt exitBid with
            | true =>
              match Nat.beq node.stage 16 && checkRejStoresFast node.accIsZero node.pend sts &&
                    rArgsCompatEnv node.accIsZero delta envOut argIdxs exitEnv with
              | true => some known
              | false => none
            | false =>
              match natTrieGetD rank tgt with
              | none => none
              | some r =>
                match Nat.blt idx r with
                | false => none
                | true =>
                  match natTrieGetD known tgt with
                  | some n' =>
                    let ok :=
                      (checkRejStoresFast node.accIsZero node.pend sts &&
                        Nat.beq n'.bid tgt && Nat.beq n'.stage node.stage && n'.pend.isNone &&
                        (!n'.accIsZero || (node.accIsZero && node.pend.isNone)) &&
                        rArgsCompatEnv node.accIsZero delta envOut argIdxs n'.envIn) ||
                      (sts.isEmpty &&
                        Nat.beq n'.bid tgt && Nat.beq n'.stage node.stage && optNatBeq n'.pend node.pend &&
                        (!n'.accIsZero || node.accIsZero) &&
                        rArgsCompatEnv node.accIsZero 0 envOut argIdxs n'.envIn)
                    match ok with | true => some known | false => none
                  | none =>
                    match sts.isEmpty && node.pend.isSome with
                    | true =>
                      match buildUnshiftArgsD 0 envOut argIdxs with
                      | none => none
                      | some out =>
                        let n' : RejNode :=
                          { bid := tgt, envIn := out, stage := node.stage, pend := node.pend, accIsZero := node.accIsZero }
                        match natTrieSetD known tgt (some n') with
                        | .empty => some .empty
                        | .node v lo hi => some (.node v lo hi)
                    | false =>
                      match checkRejStoresFast node.accIsZero node.pend sts with
                      | false => none
                      | true =>
                        match buildUnshiftArgsD delta envOut argIdxs with
                        | none => none
                        | some out =>
                          let n' : RejNode :=
                            { bid := tgt, envIn := out, stage := node.stage, pend := none, accIsZero := false }
                          match natTrieSetD known tgt (some n') with
                          | .empty => some .empty
                          | .node v lo hi => some (.node v lo hi)
          | .condBr cIdx tBid tArgs fBid fArgs =>
            match Nat.blt node.stage 16 && checkRejStoresFast node.accIsZero node.pend sts with
            | false => none
            | true =>
              let az' := match node.accIsZero with | true => node.pend.isNone | false => false
              let azAllow (n' : RejNode) : Bool := !n'.accIsZero || az'
              let nextStage := Nat.succ node.stage
              let stepPair (accBid : BlockId) (accArgs : List VarId) (rejBid : BlockId) (rejArgs : List VarId) : Option (NatTrie RejNode) :=
                match natTrieGetD rank accBid with
                | none => none
                | some rA =>
                  match Nat.blt idx rA with
                  | false => none
                  | true =>
                    let stepAcc : Option (NatTrie RejNode) :=
                      match natTrieGetD known accBid with
                      | some n' =>
                        match Nat.beq n'.bid accBid && Nat.beq n'.stage nextStage &&
                              optNatBeq n'.pend (some node.stage) && azAllow n' &&
                              rArgsCompatEnv node.accIsZero delta envOut accArgs n'.envIn with
                        | true => some known
                        | false => none
                      | none =>
                        match buildUnshiftArgsD delta envOut accArgs with
                        | none => none
                        | some accOut =>
                          let nAcc : RejNode :=
                            { bid := accBid, envIn := accOut, stage := nextStage, pend := some node.stage, accIsZero := az' }
                          match natTrieSetD known accBid (some nAcc) with
                          | .empty => some .empty
                          | .node v lo hi => some (.node v lo hi)
                    match stepAcc with
                    | none => none
                    | some known1 =>
                      match Nat.beq rejBid exitBid with
                      | true =>
                        match Nat.beq node.stage 15 && rArgsCompatEnv node.accIsZero delta envOut rejArgs exitEnv with
                        | true => some known1
                        | false => none
                      | false =>
                        match natTrieGetD rank rejBid with
                        | none => none
                        | some rR =>
                          match Nat.blt idx rR with
                          | false => none
                          | true =>
                            match natTrieGetD known1 rejBid with
                            | some n' =>
                              match Nat.beq n'.bid rejBid && Nat.beq n'.stage nextStage && n'.pend.isNone &&
                                    azAllow n' && rArgsCompatEnv node.accIsZero delta envOut rejArgs n'.envIn with
                              | true => some known1
                              | false => none
                            | none =>
                              match buildUnshiftArgsD delta envOut rejArgs with
                              | none => none
                              | some rejOut =>
                                let nRej : RejNode :=
                                  { bid := rejBid, envIn := rejOut, stage := nextStage, pend := none, accIsZero := az' }
                                match natTrieSetD known1 rejBid (some nRej) with
                                | .empty => some .empty
                                | .node v lo hi => some (.node v lo hi)
              match envOut.getD cIdx .dead with
              | .cLt c => match Nat.beq c node.stage with | true => stepPair tBid tArgs fBid fArgs | false => none
              | .cGe c => match Nat.beq c node.stage with | true => stepPair fBid fArgs tBid tArgs | false => none
              | _ => none
          | _ => none

@[expose] def checkRejTopoLoop (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (exitBid : BlockId)
    (exitEnv : List RVal) (rank : NatTrie Nat) :
    List BlockId → Nat → NatTrie RejNode → Bool
  | [], _, _ => true
  | bid :: rest, idx, known =>
    match checkRejTopoStep blkTree exitBid exitEnv rank idx known bid with
    | none => false
    | some known' => checkRejTopoLoop blkTree exitBid exitEnv rank rest (Nat.succ idx) known'

/-- Single-pass `NatTrie`-indexed checker for `checkRejLadderWith` (simulates each block once). -/
@[expose] def checkRejTopoFast (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (exitBid : BlockId)
    (exitEnv : List RVal) (rank : NatTrie Nat) (idx : Nat) (known : NatTrie RejNode) (bids : List BlockId) : Bool :=
  match blkTree with
  | .empty => checkRejTopoLoop .empty exitBid exitEnv rank bids idx known
  | .leaf v => checkRejTopoLoop (.leaf v) exitBid exitEnv rank bids idx known
  | .node s l r =>
    match forceListSpineD exitEnv with
    | [] =>
      match rank with
      | .empty => checkRejTopoLoop (.node s l r) exitBid [] .empty bids idx known
      | .node rv rlo rhi =>
        match forceNatTrieDeepD known with
        | .empty => checkRejTopoLoop (.node s l r) exitBid [] (.node rv rlo rhi) bids idx .empty
        | .node kv klo khi => checkRejTopoLoop (.node s l r) exitBid [] (.node rv rlo rhi) bids idx (.node kv klo khi)
    | e :: es =>
      match rank with
      | .empty => checkRejTopoLoop (.node s l r) exitBid (e :: es) .empty bids idx known
      | .node rv rlo rhi =>
        match forceNatTrieDeepD known with
        | .empty => checkRejTopoLoop (.node s l r) exitBid (e :: es) (.node rv rlo rhi) bids idx .empty
        | .node kv klo khi => checkRejTopoLoop (.node s l r) exitBid (e :: es) (.node rv rlo rhi) bids idx (.node kv klo khi)

@[expose] def checkRejLadderWith (fn : V4Fn) (base exitBid : BlockId)
    (initEnv exitEnv : List RVal) (topoBids : List BlockId) : Bool :=
  if !exitEnv.all RVal.isLive then false
  else
    match buildRejRankTrie topoBids 0 NatTrie.empty with
    | none => false
    | some rank =>
      match rank.get? base with
      | none => false
      | some _ =>
        let blkTree := idxTreeOfList fn.blocks
        let init : RejNode := { bid := base, envIn := initEnv, stage := 0, pend := none, accIsZero := true }
        checkRejTopoFast blkTree exitBid exitEnv rank 0 (NatTrie.empty.set base (some init)) topoBids

/-! ### 2.1 Soundness of `simRejOps` and `checkRejNodes` (Unified Split-Buffer & Flat-Stack) -/

private theorem packHalfwordsLE_set_eq_updateBytes (hws : List (BitVec 16)) {pos : Nat}
    (v : BitVec 16) (hPos : pos < hws.length) :
    packHalfwordsLE (hws.set pos v) = updateBytes (packHalfwordsLE hws) (2 * pos) (leBytes16 v) := by
  induction hws generalizing pos with
  | nil => simp at hPos
  | cons _ _ ih =>
    cases pos with
    | zero =>
      simp only [List.set_cons_zero,
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE_cons,
        Nat.mul_zero, updateBytes, List.take_zero, List.nil_append, leBytes16, List.length_cons,
        List.length_nil]
      rfl
    | succ p =>
      simp only [List.set_cons_succ,
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE_cons,
        ih (by simpa using hPos), updateBytes, leBytes16, List.length_cons, List.length_nil]
      rw [show 2 * (p + 1) = (2 * p).succ.succ by omega]
      simp [List.take_succ_cons, List.drop_succ_cons, List.cons_append]

private theorem updateBytes_slot_packHalfwordsLE {polyBs : List (BitVec 8)} {hws : List (BitVec 16)}
    {slotOff pos : Nat} (v : BitVec 16) (hHwsLen : hws.length = 272) (hPos : pos < 272)
    (hSlotOff : slotOff + 544 ≤ polyBs.length)
    (hSlot : (polyBs.drop slotOff).take 544 = packHalfwordsLE hws) :
    ((updateBytes polyBs (slotOff + 2 * pos) (leBytes16 v)).drop slotOff).take 544 =
      packHalfwordsLE (hws.set pos v) := by
  have hLen16 : (leBytes16 v).length = 2 := by simp [leBytes16]
  rw [packHalfwordsLE_set_eq_updateBytes hws v (by omega), ← hSlot]
  have hPackLen : ((polyBs.drop slotOff).take 544).length = 544 := by rw [hSlot, packHalfwordsLE_length, hHwsLen]
  apply List.ext_getElem?; intro k
  by_cases hk : k < 544
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop]
    by_cases hIn : 2 * pos ≤ k ∧ k < 2 * pos + 2
    · have ht1 : (polyBs.take (slotOff + 2 * pos)).length = slotOff + 2 * pos := by simp [List.length_take]; omega
      have ht2 : (((polyBs.drop slotOff).take 544).take (2 * pos)).length = 2 * pos := by simp [List.length_take, hPackLen]; omega
      unfold updateBytes
      rw [List.getElem?_append_left (by simp [ht1, hLen16]; omega),
          List.getElem?_append_right (by simp [ht1]; omega),
          List.getElem?_append_left (by simp [ht2, hLen16]; omega),
          List.getElem?_append_right (by simp [ht2]; omega), ht1, ht2]
      congr 1; omega
    · rw [updateBytes_getElem?_outside (by rw [hLen16]; omega) (by rw [hLen16]; omega),
          updateBytes_getElem?_outside (by rw [hPackLen, hLen16]; omega) (by rw [hLen16]; omega),
          List.getElem?_take_of_lt hk, List.getElem?_drop]
  · have hUpdLen : (updateBytes ((polyBs.drop slotOff).take 544) (2 * pos) (leBytes16 v)).length = 544 := by
      rw [updateBytes_len (by rw [hPackLen, hLen16]; omega), hPackLen]
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

private theorem bufFuncMReaches_simRejOps
    {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {passVals : List Val} {sampled acc : Nat} (hSamp : sampled < 256)
    {polyBase rateBase : BitVec 64} {slotOff rateOff polyLen : Nat} {polyIdx rateIdx : Nat}
    (hSlotOff : slotOff + 544 ≤ polyLen) (hPolyLen64 : polyLen ≤ 2 ^ 64)
    {accIsZero : Bool} (hAz : accIsZero = true → acc = 0)
    {ops : List Op} {senv senv' : List RVal} {env : List Val} {sts : List (RVal × RVal)}
    {pend : Option Nat} {polyBs rateBs : List (BitVec 8)} {rs : RegEnv} {m : BufMem}
    {α : Type} {k : List Val → RegEnv → ProofLib.Core.V5.FuncM α} {Q : α → BufMem → Prop}
    (hSim : simRejOps accIsZero ops senv = some (senv', sts))
    (hStChk : checkRejStores accIsZero pend sts = true)
    (hAccLt : pend.isSome = true → acc < 16)
    (hEnv : REnvMatches passVals sampled (polyBase + BitVec.ofNat 64 slotOff)
      (rateBase + BitVec.ofNat 64 rateOff) ((rateBs.drop rateOff).take 24) acc senv env)
    (hPolyLen : polyBs.length = polyLen)
    (hRateLen64 : rateBs.length ≤ 2 ^ 64) (hRateOff : rateOff + 24 ≤ rateBs.length)
    (hSameDisj : polyIdx = rateIdx →
      polyBase = rateBase ∧ polyBs = rateBs ∧ (slotOff + 544 ≤ rateOff ∨ rateOff + 24 ≤ slotOff))
    (hPolyAt : m[polyIdx]? = some (.init polyBase .full polyBs))
    (hRateAt : m[rateIdx]? = some (.init rateBase .full rateBs))
    (hCont : ∀ env',
      REnvMatches passVals sampled (polyBase + BitVec.ofNat 64 slotOff)
        (rateBase + BitVec.ofNat 64 rateOff) ((rateBs.drop rateOff).take 24) acc senv' env' →
      match pend with
      | none => BufFuncMReaches m (k env' rs) Q arm64BufRawSem
      | some c =>
        let polyBs' := updateBytes polyBs (slotOff + 2 * (sampled + acc))
          (leBytes16 (BitVec.ofNat 16 (rejCand ((rateBs.drop rateOff).take 24) c)))
        BufFuncMReaches (m.set polyIdx (.init polyBase .full polyBs')) (k env' rs) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.map .orig) env rs k) Q arm64BufRawSem := by
  induction ops generalizing senv env sts pend polyBs rateBs m with
  | nil =>
    simp only [simRejOps, Option.some.injEq, Prod.mk.injEq] at hSim; rcases hSim with ⟨rfl, rfl⟩
    cases pend with | none => exact hCont env hEnv | some _ => simp [checkRejStores] at hStChk
  | cons op rest ih =>
    match op, hSim with
    | .pure pOp argIdxs, hSim =>
      dsimp only [simRejOps] at hSim
      cases hp : simRejPure accIsZero pOp (argIdxs.map (rEnvGet senv)) with
      | none => rw [hp] at hSim; cases hSim
      | some v =>
        rw [hp] at hSim
        have hArgsM : REnvMatches passVals sampled (polyBase + BitVec.ofNat 64 slotOff)
            (rateBase + BitVec.ofNat 64 rateOff) ((rateBs.drop rateOff).take 24) acc
            (argIdxs.map (rEnvGet senv)) (envGetList env argIdxs) := by
          clear hp hSim ih hCont
          induction argIdxs with | nil => exact .nil | cons i _ ihA => exact .cons (rEnvMatches_get hEnv i) ihA
        exact ih hSim hStChk hAccLt (.cons (simRejPure_sound (symAddr := symAddr) (ab := ab) (tls := tls) hAz hp hArgsM) hEnv)
          hPolyLen hRateLen64 hRateOff hSameDisj hPolyAt hRateAt hCont
    | .load .w8 addrIdx, hSim =>
      dsimp only [simRejOps] at hSim
      cases ha : rEnvGet senv addrIdx with
      | ldAddr i =>
        rw [ha] at hSim
        by_cases hi : i < 24
        · simp only [hi, ↓reduceIte] at hSim
          have hAddrM := rEnvMatches_get hEnv addrIdx; rw [ha] at hAddrM
          have hAddrEq : (envGet env addrIdx).as64 = rateBase + BitVec.ofNat 64 (rateOff + i) := by
            rw [hAddrM]; simp [RVal.denote, Val.as64, BitVec.add_assoc, BitVec.ofNat_add]
          have hlt : rateOff + i < rateBs.length := by omega
          have hRd := BufCell.read_init_w8 rateBase .full rateBs (rateOff + i) hRateLen64 hlt
          rw [← hAddrEq] at hRd
          have hByteEq : rateBs[rateOff + i] = ((rateBs.drop rateOff).take 24).getD i 0#8 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_eq_getElem hlt]
          refine BufFuncMReaches.load_at hRateAt hRd ?_
          rw [hByteEq]
          exact ih hSim hStChk hAccLt (.cons rfl hEnv) hPolyLen hRateLen64 hRateOff hSameDisj hPolyAt hRateAt hCont
        · simp only [hi, ↓reduceIte] at hSim; cases hSim
      | _ => rw [ha] at hSim; cases hSim
    | .store .w16 addrIdx valIdx, hSim =>
      dsimp only [simRejOps] at hSim
      cases hRest : simRejOps accIsZero rest senv with
      | none => rw [hRest] at hSim; cases hSim
      | some res =>
        rcases res with ⟨senv1, sts1⟩; rw [hRest] at hSim
        simp only [Option.some.injEq, Prod.mk.injEq] at hSim; rcases hSim with ⟨rfl, rfl⟩
        cases pend with
        | none => simp [checkRejStores] at hStChk
        | some c =>
          cases sts1 with
          | cons _ _ => simp [checkRejStores] at hStChk
          | nil =>
            dsimp only [checkRejStores] at hStChk
            cases hValR : rEnvGet senv valIdx with
            | c16 c' =>
              rw [hValR] at hStChk
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hStChk
              rcases hStChk with ⟨⟨hcLt, rfl⟩, hAddrR⟩
              have hAcc16 : acc < 16 := hAccLt rfl
              have hAddrM := rEnvMatches_get hEnv addrIdx
              have hValM := rEnvMatches_get hEnv valIdx; rw [hValR] at hValM
              have hAddrEq : (envGet env addrIdx).as64 = polyBase + BitVec.ofNat 64 (slotOff + 2 * (sampled + acc)) := by
                rcases hAddrR with hSt0 | ⟨hAzT, hWb⟩
                · rw [hSt0] at hAddrM; rw [hAddrM]; simp [RVal.denote, Val.as64, BitVec.add_assoc, BitVec.ofNat_add]
                · have hAcc0 := hAz hAzT; subst hAcc0; rw [hWb] at hAddrM; rw [hAddrM]
                  simp [RVal.denote, Val.as64, BitVec.add_assoc, BitVec.ofNat_add]
              have hWr := BufCell.write_init_at polyBase polyBs (slotOff + 2 * (sampled + acc))
                .w16 (envGet env valIdx) (by omega) (by simp [MemW.bytes]; omega)
              rw [← hAddrEq] at hWr
              have hPolyLt : polyIdx < m.length := (List.getElem?_eq_some_iff.mp hPolyAt).1
              refine BufFuncMReaches.store_at hPolyAt hWr ?_
              dsimp only [RVal.Matches, RVal.denote] at hValM
              rw [bufMem_replaceAt_singleton hPolyLt, hValM, ProofLib.V4.Tactics.val_encodeLE_w16]
              set v16 := BitVec.ofNat 16 (rejCand ((rateBs.drop rateOff).take 24) c)
              set polyBs' := updateBytes polyBs (slotOff + 2 * (sampled + acc)) (leBytes16 v16)
              have hLen16 : (leBytes16 v16).length = 2 := by simp [leBytes16]
              have hPolyLen' : polyBs'.length = polyLen := by rw [updateBytes_len (by rw [hLen16]; omega), hPolyLen]
              by_cases hEqIdx : polyIdx = rateIdx
              · subst hEqIdx; obtain ⟨rfl, rfl, hDisj⟩ := hSameDisj rfl
                have hChunkEq : (polyBs'.drop rateOff).take 24 = (polyBs.drop rateOff).take 24 :=
                  updateBytes_drop_take_disjoint (by rw [hLen16]; omega) (by rw [hLen16]; omega)
                have hPolyAt' : (m.set polyIdx (.init polyBase .full polyBs'))[polyIdx]? =
                    some (.init polyBase .full polyBs') := List.getElem?_set_self hPolyLt
                refine ih (pend := none) (polyBs := polyBs') (rateBs := polyBs') hRest rfl
                  (fun h => by cases h) (by rw [hChunkEq]; exact hEnv) hPolyLen' (by omega)
                  (by omega) (fun _ => ⟨rfl, rfl, hDisj⟩) hPolyAt' hPolyAt' fun env' hEnv' => ?_
                rw [hChunkEq] at hEnv'; exact hCont env' hEnv'
              · exact ih (pend := none) (polyBs := polyBs') (rateBs := rateBs) hRest rfl
                  (fun h => by cases h) hEnv hPolyLen' hRateLen64 hRateOff (fun h => absurd h hEqIdx)
                  (List.getElem?_set_self hPolyLt) (by rw [List.getElem?_set_ne hEqIdx, hRateAt]) hCont
            | _ => rw [hValR] at hStChk; simp at hStChk

private theorem promoteBlock_ops_empty_eq (bid : BlockId) (blk : V4Block) :
    (promoteBlock Mem2RegPlan.empty bid blk).ops = blk.ops.map .orig := by
  simp only [promoteBlock, Mem2RegPlan.empty]
  exact ProofLib.Core.V5.promoteOps_empty _ blk.ops

private theorem bufReaches_rejNodes_core
    {fn : V4Fn} {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {exitBid : BlockId} {exitEnv : List RVal}
    {passVals : List Val} {sampled : Nat} (hSamp : sampled < 256)
    {polyBase rateBase : BitVec 64} {slotOff rateOff polyLen : Nat} {polyIdx rateIdx : Nat}
    (hSlotOff : slotOff + 544 ≤ polyLen) (hPolyLen64 : polyLen ≤ 2 ^ 64)
    (hSameDisj : polyIdx = rateIdx → slotOff + 544 ≤ rateOff ∨ rateOff + 24 ≤ slotOff)
    {rs : RegEnv} :
    ∀ nodes : List RejNode,
      checkRejNodesSpec fn exitBid exitEnv nodes = true →
      (∀ n ∈ nodes, n.stage ≤ 16 ∧ ∀ v ∈ n.envIn, v.isLive = true) →
      ∀ n ∈ nodes, ∀ (acc : Nat) (hws : List (BitVec 16))
        (polyBs rateBs : List (BitVec 8)) (m : BufMem),
        (n.accIsZero = true → acc = 0) →
        acc ≤ n.stage →
        (n.pend.isSome = true → acc + 1 ≤ n.stage) →
        hws.length = 272 → polyBs.length = polyLen →
        rateBs.length ≤ 2 ^ 64 → rateOff + 24 ≤ rateBs.length →
        (polyIdx = rateIdx → polyBase = rateBase ∧ polyBs = rateBs) →
        (polyBs.drop slotOff).take 544 = packHalfwordsLE hws →
        m[polyIdx]? = some (.init polyBase .full polyBs) →
        m[rateIdx]? = some (.init rateBase .full rateBs) →
        (∀ polyBsFinal : List (BitVec 8),
          polyBsFinal.length = polyLen →
          (polyBsFinal.drop slotOff).take 544 =
            packHalfwordsLE (rejWriteCandidates
              (rejWritePend hws (sampled + acc) ((rateBs.drop rateOff).take 24) n.pend)
              (sampled + acc + (if n.pend.isSome then 1 else 0))
              (rejCandsFrom ((rateBs.drop rateOff).take 24) n.stage)) →
          (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → polyBsFinal[i]? = polyBs[i]?) →
          BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop exitBid
            (exitEnv.map (RVal.denote passVals sampled (polyBase + BitVec.ofNat 64 slotOff)
              (rateBase + BitVec.ofNat 64 rateOff) ((rateBs.drop rateOff).take 24)
              (acc + (if n.pend.isSome then 1 else 0) +
                (rejCandsFrom ((rateBs.drop rateOff).take 24) n.stage).length)))
            rs (m.set polyIdx (.init polyBase .full polyBsFinal)) arm64BufRawSem) →
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop n.bid
          (n.envIn.map (RVal.denote passVals sampled (polyBase + BitVec.ofNat 64 slotOff)
            (rateBase + BitVec.ofNat 64 rateOff) ((rateBs.drop rateOff).take 24) acc))
          rs m arm64BufRawSem := by
  intro nodes
  induction nodes with
  | nil => intro _ _ _ h; cases h
  | cons node rest ih =>
    intro hChk hLive n hn acc hws polyBs rateBs m hAz hAccLe hPendLe
      hHwsLen hPolyLen hRateLen64 hRateOff hSameEq hSlot hPolyAt hRateAt hCont
    simp only [checkRejNodesSpec, Bool.and_eq_true] at hChk
    rcases hChk with ⟨hNodeChk, hRestChk⟩
    have hRestLive : ∀ n' ∈ rest, n'.stage ≤ 16 ∧ ∀ v ∈ n'.envIn, v.isLive = true :=
      fun n' hn' => hLive n' (List.Mem.tail _ hn')
    have hNodeStg : node.stage ≤ 16 := (hLive node (List.Mem.head _)).1
    cases hn with
    | tail _ hInRest =>
      exact ih hRestChk hRestLive n hInRest acc hws polyBs rateBs m hAz hAccLe hPendLe
        hHwsLen hPolyLen hRateLen64 hRateOff hSameEq hSlot hPolyAt hRateAt hCont
    | head =>
      set chunk := (rateBs.drop rateOff).take 24
      set slotPtr := polyBase + BitVec.ofNat 64 slotOff
      set chunkBase := rateBase + BitVec.ofNat 64 rateOff
      set delta := if node.pend.isSome then 1 else 0
      unfold checkRejNode at hNodeChk
      cases hBlk : fn.blocks[node.bid]? with
      | none => simp [hBlk] at hNodeChk
      | some blk =>
        simp only [hBlk] at hNodeChk
        cases hSim : simRejOps node.accIsZero blk.ops node.envIn.reverse with
        | none => simp [hSim] at hNodeChk
        | some res =>
          rcases res with ⟨envOut, sts⟩; simp only [hSim] at hNodeChk
          have hOps := promoteBlock_ops_empty_eq node.bid blk
          have hEnv0 := rEnvMatches_map (passVals := passVals) (sampled := sampled)
            (slotPtr := slotPtr) (chunkBase := chunkBase) (chunk := chunk) (acc := acc) node.envIn.reverse
          have hPolyLt : polyIdx < m.length := (List.getElem?_eq_some_iff.mp hPolyAt).1
          let mkPost : List (BitVec 8) :=
            match node.pend with
            | none => polyBs
            | some c => updateBytes polyBs (slotOff + 2 * (sampled + acc))
                (leBytes16 (BitVec.ofNat 16 (rejCand chunk c)))
          have hPostProps (hPendLt : node.pend.isSome = true → acc < 16) :
              mkPost.length = polyLen ∧
              (mkPost.drop slotOff).take 544 = packHalfwordsLE (rejWritePend hws (sampled + acc) chunk node.pend) ∧
              (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → mkPost[i]? = polyBs[i]?) ∧
              (polyIdx = rateIdx → (mkPost.drop rateOff).take 24 = chunk) := by
            dsimp only [mkPost]
            cases hp : node.pend with
            | none => exact ⟨hPolyLen, hSlot, fun _ _ => rfl, fun h => by rw [(hSameEq h).2]⟩
            | some c =>
              have hAcc16 : acc < 16 := hPendLt (by simp [hp])
              have hLen16 : (leBytes16 (BitVec.ofNat 16 (rejCand chunk c))).length = 2 := by simp [leBytes16]
              refine ⟨by rw [updateBytes_len (by rw [hLen16]; omega), hPolyLen],
                updateBytes_slot_packHalfwordsLE _ hHwsLen (by omega) (by omega) hSlot,
                fun i hout => updateBytes_getElem?_outside (by rw [hLen16]; omega) (by rw [hLen16]; omega),
                fun hEq => by
                  have hD := hSameDisj hEq
                  rw [updateBytes_drop_take_disjoint (by rw [hLen16]; omega) (by rw [hLen16]; omega), (hSameEq hEq).2]⟩
          -- Unified continuation dispatch into `ih` across both `polyIdx = rateIdx` and `polyIdx ≠ rateIdx`:
          have hCallNext : ∀ (n' : RejNode), n' ∈ rest →
              (n'.accIsZero = true → acc + delta = 0) →
              acc + delta ≤ n'.stage →
              (n'.pend.isSome = true → acc + delta + 1 ≤ n'.stage) →
              (∀ hws1,
                rejWriteCandidates (rejWritePend hws1 (sampled + (acc + delta)) chunk n'.pend)
                  (sampled + (acc + delta) + (if n'.pend.isSome then 1 else 0)) (rejCandsFrom chunk n'.stage) =
                rejWriteCandidates hws1 (sampled + acc + delta) (rejCandsFrom chunk node.stage)) →
              (acc + delta + (if n'.pend.isSome then 1 else 0) + (rejCandsFrom chunk n'.stage).length =
                acc + delta + (rejCandsFrom chunk node.stage).length) →
              BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop n'.bid
                (n'.envIn.map (RVal.denote passVals sampled slotPtr chunkBase chunk (acc + delta)))
                rs (m.set polyIdx (.init polyBase .full mkPost)) arm64BufRawSem := by
            intro n' hn' hAz' hAcc' hPend' hWrEq hLenEq
            obtain ⟨hPL, hPS, hPO, hPChunk⟩ := hPostProps (fun h => by have := hPendLe h; omega)
            have hPolyAt' : (m.set polyIdx (.init polyBase .full mkPost))[polyIdx]? =
                some (.init polyBase .full mkPost) := List.getElem?_set_self hPolyLt
            by_cases hEqIdx : polyIdx = rateIdx
            · subst hEqIdx
              have hChunk' : (mkPost.drop rateOff).take 24 = chunk := hPChunk rfl
              have hRes := ih hRestChk hRestLive n' hn' (acc + delta)
                (rejWritePend hws (sampled + acc) chunk node.pend)
                mkPost mkPost (m.set polyIdx (.init polyBase .full mkPost))
                hAz' hAcc' hPend' (by simp [hHwsLen]) hPL (by omega)
                (by rw [hPL, ← hPolyLen, (hSameEq rfl).2]; exact hRateOff)
                (fun _ => ⟨(hSameEq rfl).1, rfl⟩) hPS hPolyAt'
                (by rw [← (hSameEq rfl).1]; exact hPolyAt')
                (fun pF hpFL hpFS hpFO => by
                  rw [hChunk'] at hpFS ⊢
                  rw [hWrEq] at hpFS
                  rw [hLenEq, List.set_set]
                  simpa [chunkBase, (hSameEq rfl).1] using
                    hCont pF hpFL hpFS (fun i hi => by rw [hpFO i hi, hPO i hi]))
              simpa [hChunk', (hSameEq rfl).1] using hRes
            · exact ih hRestChk hRestLive n' hn' (acc + delta)
                (rejWritePend hws (sampled + acc) chunk node.pend)
                mkPost rateBs (m.set polyIdx (.init polyBase .full mkPost))
                hAz' hAcc' hPend' (by simp [hHwsLen]) hPL hRateLen64 hRateOff
                (fun h => absurd h hEqIdx) hPS hPolyAt'
                (by rw [List.getElem?_set_ne hEqIdx, hRateAt])
                (fun pF hpFL hpFS hpFO => by
                  rw [hWrEq] at hpFS
                  rw [hLenEq, List.set_set]
                  exact hCont pF hpFL hpFS (fun i hi => by rw [hpFO i hi, hPO i hi]))
          -- Helper for stepping a block with `checkRejStores` to `(tgtBid, expArgs, mkPost)`:
          have hStepTo : ∀ (hStChk : checkRejStores node.accIsZero node.pend sts = true)
              (tgtBid : BlockId) (expArgs : List RVal),
              (∀ env', REnvMatches passVals sampled slotPtr chunkBase chunk acc envOut env' →
                evalPromotedTerm blk.term env' rs =
                  .ret (.jump tgtBid (expArgs.map (RVal.denote passVals sampled slotPtr chunkBase chunk (acc + delta))) rs)) →
              BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tgtBid
                (expArgs.map (RVal.denote passVals sampled slotPtr chunkBase chunk (acc + delta)))
                rs (m.set polyIdx (.init polyBase .full mkPost)) arm64BufRawSem →
              BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop node.bid
                (node.envIn.map (RVal.denote passVals sampled slotPtr chunkBase chunk acc)) rs m arm64BufRawSem := by
            intro hStChk tgtBid expArgs hTermEval hNext
            refine BufReaches.stepMid _ _ _ _
              (fun out m' => out = .jump tgtBid
                (expArgs.map (RVal.denote passVals sampled slotPtr chunkBase chunk (acc + delta))) rs ∧
                m' = m.set polyIdx (.init polyBase .full mkPost))
              ?_ (fun _ _ _ h => by cases h.1) (fun _ _ _ _ ⟨hOut, hM'⟩ => by cases hOut; subst hM'; exact hNext)
            rw [evalPromotedBlockStep_of_eq fn Mem2RegPlan.empty symAddr ab tls node.bid hBlk,
              hOps, ← List.map_reverse]
            refine bufFuncMReaches_simRejOps hSamp hSlotOff hPolyLen64 hAz hSim hStChk
              (fun h => by have := hPendLe h; omega) hEnv0 hPolyLen hRateLen64 hRateOff
              (fun h => ⟨(hSameEq h).1, (hSameEq h).2, hSameDisj h⟩) hPolyAt hRateAt fun env' hEnv' => ?_
            rw [hTermEval env' hEnv']
            cases hp : node.pend with
            | none => refine BufFuncMReaches.ret ⟨rfl, ?_⟩; dsimp only [mkPost]; rw [hp, list_set_eq_self hPolyAt]
            | some c => refine BufFuncMReaches.ret ⟨rfl, ?_⟩; dsimp only [mkPost]; rw [hp]
          cases hTerm : blk.term with
          | br tgt argIdxs =>
            simp only [hTerm] at hNodeChk
            by_cases hExit : (tgt == exitBid) = true
            · simp only [hExit, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hNodeChk
              rcases hNodeChk with ⟨⟨hStg16, hStChk⟩, hArgsOk⟩
              have hTgtEq : tgt = exitBid := beq_iff_eq.mp hExit
              refine hStepTo hStChk exitBid exitEnv (fun env' hEnv' => by
                rw [hTerm]; dsimp only [evalPromotedTerm]; rw [hTgtEq, rArgsCompat_sound hAz hEnv' hArgsOk]) ?_
              obtain ⟨hPL, hPS, hPO, _⟩ := hPostProps (fun h => by have := hPendLe h; omega)
              have hCands0 : rejCandsFrom chunk node.stage = [] := rejCandsFrom_ge_16 chunk (by omega)
              simpa [hCands0, delta] using hCont mkPost hPL (by simp [hCands0, rejWriteCandidates, hPS]) hPO
            · simp only [Bool.eq_false_iff.mpr hExit, Bool.false_eq_true, ↓reduceIte,
                Bool.or_eq_true, Bool.and_eq_true] at hNodeChk
              rcases hNodeChk with ⟨hStChk, hAny⟩ | ⟨hStsEmpty, hAny⟩
              · rw [List.any_eq_true] at hAny; rcases hAny with ⟨n', hn'Mem, hN'⟩
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hN'
                rcases hN' with ⟨⟨⟨⟨hBid, hStg⟩, hPendNone⟩, hAzNext⟩, hArgsOk⟩
                refine hStepTo hStChk n'.bid n'.envIn (fun env' hEnv' => by
                  rw [hTerm]; dsimp only [evalPromotedTerm]; rw [hBid, rArgsCompat_sound hAz hEnv' hArgsOk]) ?_
                refine hCallNext n' hn'Mem
                  (fun hT => by
                    rcases hAzNext with hF | ⟨hAz0, hPN⟩
                    · rw [hF] at hT; cases hT
                    · rw [hAz hAz0]
                      cases hp : node.pend with
                      | none => simp [delta, hp]
                      | some _ => simp [hp] at hPN)
                  (by
                    rw [hStg]
                    cases hp : node.pend with
                    | none => dsimp only [delta]; simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; omega
                    | some _ => have := hPendLe (by simp [hp]); dsimp only [delta]; simp only [hp, Option.isSome_some, ↓reduceIte]; omega)
                  (by simp [hPendNone])
                  (fun hws1 => by simp [hPendNone, hStg, rejWritePend, Nat.add_assoc])
                  (by simp [hPendNone, hStg])
              · rw [List.isEmpty_iff] at hStsEmpty; rw [List.any_eq_true] at hAny
                rcases hAny with ⟨n', hn'Mem, hN'⟩
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hN'
                rcases hN' with ⟨⟨⟨⟨hBid, hStg⟩, hPendEq⟩, hAzNext⟩, hArgsOk⟩
                refine BufReaches.stepMid _ _ _ _
                  (fun out m' => out = .jump n'.bid (n'.envIn.map (RVal.denote passVals sampled slotPtr chunkBase chunk acc)) rs ∧ m' = m)
                  ?_ (fun _ _ _ h => by cases h.1) ?_
                · rw [evalPromotedBlockStep_of_eq fn Mem2RegPlan.empty symAddr ab tls node.bid hBlk, hOps, ← List.map_reverse]
                  refine bufFuncMReaches_simRejOps (pend := none) hSamp hSlotOff hPolyLen64 hAz hSim
                    (by simp [checkRejStores, hStsEmpty]) (fun h => by cases h) hEnv0 hPolyLen hRateLen64 hRateOff
                    (fun h => ⟨(hSameEq h).1, (hSameEq h).2, hSameDisj h⟩) hPolyAt hRateAt fun env' hEnv' => ?_
                  rw [hTerm]; dsimp only [evalPromotedTerm]
                  have hA := rArgsCompat_sound hAz hEnv' hArgsOk; simp only [Nat.add_zero] at hA
                  exact BufFuncMReaches.ret ⟨by rw [hBid, hA], rfl⟩
                · rintro _ _ _ m' ⟨hOut, hM'⟩; cases hOut; rw [hM']
                  exact ih hRestChk hRestLive n' hn'Mem acc hws polyBs rateBs m
                    (fun hT => by
                      rcases hAzNext with hF | hAz0
                      · rw [hF] at hT; cases hT
                      · exact hAz hAz0)
                    (by omega) (by rw [hPendEq, hStg]; exact hPendLe)
                    hHwsLen hPolyLen hRateLen64 hRateOff hSameEq hSlot hPolyAt hRateAt
                    (by rw [hPendEq, hStg]; exact hCont)
          | condBr cIdx tBid tArgs fBid fArgs =>
            simp only [hTerm] at hNodeChk
            split at hNodeChk; · cases hNodeChk
            rename_i hPre
            have hStgLt : node.stage < 16 := by
              by_contra hge; exact hPre (by simp [show ¬(node.stage < 16) from hge])
            have hStChk : checkRejStores node.accIsZero node.pend sts = true := by
              by_contra hne; exact hPre (by simp [Bool.eq_false_iff.mpr hne])
            have hCandsStep := rejCandsFrom_step chunk hStgLt
            have hBranch : ∃ (accBid rejBid : BlockId) (accArgs rejArgs : List VarId),
                (∀ env', REnvMatches passVals sampled slotPtr chunkBase chunk acc envOut env' →
                  evalPromotedTerm (.condBr cIdx tBid tArgs fBid fArgs) env' rs =
                    if rejCand chunk node.stage < mlkemQ then .ret (.jump accBid (envGetList env' accArgs) rs)
                    else .ret (.jump rejBid (envGetList env' rejArgs) rs)) ∧
                (rest.any fun n' =>
                  n'.bid == accBid && n'.stage == node.stage + 1 && n'.pend == some node.stage &&
                  (!n'.accIsZero || (node.accIsZero && node.pend.isNone)) &&
                  rArgsCompat node.accIsZero delta (accArgs.map (rEnvGet envOut)) n'.envIn) = true ∧
                (if rejBid == exitBid then
                  node.stage == 15 && rArgsCompat node.accIsZero delta (rejArgs.map (rEnvGet envOut)) exitEnv
                 else
                  rest.any fun n' =>
                    n'.bid == rejBid && n'.stage == node.stage + 1 && n'.pend == none &&
                    (!n'.accIsZero || (node.accIsZero && node.pend.isNone)) &&
                    rArgsCompat node.accIsZero delta (rejArgs.map (rEnvGet envOut)) n'.envIn) = true := by
              cases hCond : rEnvGet envOut cIdx with
              | cLt c =>
                rw [hCond] at hNodeChk; simp only [Bool.and_eq_true] at hNodeChk
                rcases hNodeChk with ⟨hCEq, hAccOk, hRejOk⟩
                have hCEq' : c = node.stage := beq_iff_eq.mp hCEq
                refine ⟨tBid, fBid, tArgs, fArgs, fun env' hEnv' => ?_, hAccOk, hRejOk⟩
                have hCM := rEnvMatches_get hEnv' cIdx; rw [hCond, hCEq'] at hCM
                dsimp only [evalPromotedTerm]; rw [hCM]; dsimp only [RVal.denote, Val.asBool]
                by_cases hc : rejCand chunk node.stage < mlkemQ <;> simp [hc]
              | cGe c =>
                rw [hCond] at hNodeChk; simp only [Bool.and_eq_true] at hNodeChk
                rcases hNodeChk with ⟨hCEq, hAccOk, hRejOk⟩
                have hCEq' : c = node.stage := beq_iff_eq.mp hCEq
                refine ⟨fBid, tBid, fArgs, tArgs, fun env' hEnv' => ?_, hAccOk, hRejOk⟩
                have hCM := rEnvMatches_get hEnv' cIdx; rw [hCond, hCEq'] at hCM
                dsimp only [evalPromotedTerm]; rw [hCM]; dsimp only [RVal.denote, Val.asBool]
                by_cases hc : rejCand chunk node.stage < mlkemQ <;> simp [hc]
              | _ => rw [hCond] at hNodeChk; cases hNodeChk
            rcases hBranch with ⟨accBid, rejBid, accArgs, rejArgs, hEvalTerm, hAccAny, hRejCond⟩
            have hDeltaLe : delta ≤ 1 := by dsimp only [delta]; cases node.pend <;> simp
            have hDelta0 : node.pend.isNone = true → delta = 0 := by dsimp only [delta]; cases node.pend <;> simp
            by_cases hCandLt : rejCand chunk node.stage < mlkemQ
            · rw [List.any_eq_true] at hAccAny; rcases hAccAny with ⟨n', hn'Mem, hN'⟩
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hN'
              rcases hN' with ⟨⟨⟨⟨hBid, hStg⟩, hPendSome⟩, hAzNext⟩, hArgsOk⟩
              refine hStepTo hStChk n'.bid n'.envIn (fun env' hEnv' => by
                rw [hTerm, hEvalTerm env' hEnv']; simp only [hCandLt, ↓reduceIte]
                rw [hBid, rArgsCompat_sound hAz hEnv' hArgsOk]) ?_
              refine hCallNext n' hn'Mem
                (fun hT => by
                  rcases hAzNext with hF | ⟨hAz0, hPN⟩
                  · rw [hF] at hT; cases hT
                  · rw [hAz hAz0, hDelta0 hPN])
                (by omega)
                (fun _ => by
                  cases hp : node.pend with
                  | none => dsimp only [delta]; simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; omega
                  | some _ => have := hPendLe (by simp [hp]); dsimp only [delta]; simp only [hp, Option.isSome_some, ↓reduceIte]; omega)
                (fun hws1 => by
                  rw [hCandsStep, hPendSome, hStg]
                  simp only [hCandLt, ↓reduceIte, List.cons_append, List.nil_append, rejWritePend,
                    rejWriteCandidates, Option.isSome_some, Nat.add_assoc])
                (by rw [hCandsStep, hPendSome, hStg]; simp [hCandLt]; omega)
            · by_cases hRejExit : (rejBid == exitBid) = true
              · simp only [hRejExit, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hRejCond
                rcases hRejCond with ⟨hStg15, hArgsOk⟩
                have hRejEq : rejBid = exitBid := beq_iff_eq.mp hRejExit
                refine hStepTo hStChk exitBid exitEnv (fun env' hEnv' => by
                  rw [hTerm, hEvalTerm env' hEnv']; simp only [hCandLt, ↓reduceIte]
                  rw [hRejEq, rArgsCompat_sound hAz hEnv' hArgsOk]) ?_
                obtain ⟨hPL, hPS, hPO, _⟩ := hPostProps (fun h => by have := hPendLe h; omega)
                have hCands0 : rejCandsFrom chunk node.stage = [] := by
                  rw [hCandsStep]; simp only [hCandLt, ↓reduceIte, List.nil_append]
                  exact rejCandsFrom_ge_16 chunk (by omega)
                simpa [hCands0, delta] using hCont mkPost hPL (by simp [hCands0, rejWriteCandidates, hPS]) hPO
              · simp only [Bool.eq_false_iff.mpr hRejExit, Bool.false_eq_true, ↓reduceIte] at hRejCond
                rw [List.any_eq_true] at hRejCond; rcases hRejCond with ⟨n', hn'Mem, hN'⟩
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hN'
                rcases hN' with ⟨⟨⟨⟨hBid, hStg⟩, hPendNone⟩, hAzNext⟩, hArgsOk⟩
                refine hStepTo hStChk n'.bid n'.envIn (fun env' hEnv' => by
                  rw [hTerm, hEvalTerm env' hEnv']; simp only [hCandLt, ↓reduceIte]
                  rw [hBid, rArgsCompat_sound hAz hEnv' hArgsOk]) ?_
                have hCandsEq : rejCandsFrom chunk n'.stage = rejCandsFrom chunk node.stage := by
                  rw [hCandsStep, hStg]; simp only [hCandLt, ↓reduceIte, List.nil_append]
                refine hCallNext n' hn'Mem
                  (fun hT => by
                    rcases hAzNext with hF | ⟨hAz0, hPN⟩
                    · rw [hF] at hT; cases hT
                    · rw [hAz hAz0, hDelta0 hPN])
                  (by omega)
                  (by simp [hPendNone])
                  (fun hws1 => by simp [hPendNone, hCandsEq, rejWritePend, Nat.add_assoc])
                  (by simp [hPendNone, hCandsEq])
          | _ => simp [hTerm] at hNodeChk

/-- Split-buffer (`polyIdx ≠ rateIdx`) `BufReaches` soundness for `checkRejNodes`. -/
theorem bufReaches_rejNodes_of_check
    {fn : V4Fn} {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {exitBid : BlockId} {exitEnv : List RVal}
    {passVals : List Val} {sampled : Nat} (hSamp : sampled < 256)
    {polyBase rateBase : BitVec 64} {slotOff rateOff polyLen : Nat}
    {polyBs rateBs : List (BitVec 8)} {polyIdx rateIdx : Nat} (hNeIdx : polyIdx ≠ rateIdx)
    (hSlotOff : slotOff + 544 ≤ polyLen) (hPolyLen : polyBs.length = polyLen)
    (hPolyLen64 : polyLen ≤ 2 ^ 64)
    (hRateLen64 : rateBs.length ≤ 2 ^ 64) (hRateOff : rateOff + 24 ≤ rateBs.length)
    {rs : RegEnv} {nodes : List RejNode} {n : RejNode}
    (hChk : checkRejNodes fn exitBid exitEnv nodes = true)
    (hLive : ∀ n' ∈ nodes, n'.stage ≤ 16 ∧ ∀ v ∈ n'.envIn, v.isLive = true)
    (hMem : n ∈ nodes) {acc : Nat} {hws : List (BitVec 16)} {m : BufMem}
    (hAz : n.accIsZero = true → acc = 0) (hAccLe : acc ≤ n.stage)
    (hPendLe : n.pend.isSome = true → acc + 1 ≤ n.stage)
    (hHwsLen : hws.length = 272)
    (hSlot : (polyBs.drop slotOff).take 544 = packHalfwordsLE hws)
    (hPolyAt : m[polyIdx]? = some (.init polyBase .full polyBs))
    (hRateAt : m[rateIdx]? = some (.init rateBase .full rateBs))
    (hCont : ∀ polyBsFinal : List (BitVec 8),
      polyBsFinal.length = polyLen →
      (polyBsFinal.drop slotOff).take 544 =
        packHalfwordsLE (rejWriteCandidates
          (rejWritePend hws (sampled + acc) ((rateBs.drop rateOff).take 24) n.pend)
          (sampled + acc + (if n.pend.isSome then 1 else 0))
          (rejCandsFrom ((rateBs.drop rateOff).take 24) n.stage)) →
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → polyBsFinal[i]? = polyBs[i]?) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop exitBid
        (exitEnv.map (RVal.denote passVals sampled (polyBase + BitVec.ofNat 64 slotOff)
          (rateBase + BitVec.ofNat 64 rateOff) ((rateBs.drop rateOff).take 24)
          (acc + (if n.pend.isSome then 1 else 0) +
            (rejCandsFrom ((rateBs.drop rateOff).take 24) n.stage).length)))
        rs (m.set polyIdx (.init polyBase .full polyBsFinal)) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop n.bid
      (n.envIn.map (RVal.denote passVals sampled (polyBase + BitVec.ofNat 64 slotOff)
        (rateBase + BitVec.ofNat 64 rateOff) ((rateBs.drop rateOff).take 24) acc))
      rs m arm64BufRawSem :=
  bufReaches_rejNodes_core hSamp hSlotOff hPolyLen64 (fun h => absurd h hNeIdx)
    nodes ((checkRejNodesFast_eq fn exitBid exitEnv nodes).symm.trans hChk) hLive n hMem acc hws polyBs rateBs m hAz hAccLe hPendLe hHwsLen hPolyLen
    hRateLen64 hRateOff (fun h => absurd h hNeIdx) hSlot hPolyAt hRateAt hCont

/-- Flat-stack (`polyIdx = rateIdx`, disjoint `slotOff` & `rateOff`) `BufReaches` soundness. -/
theorem bufReaches_rejNodes_flat_of_check
    {fn : V4Fn} {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {exitBid : BlockId} {exitEnv : List RVal}
    {passVals : List Val} {sampled : Nat} (hSamp : sampled < 256)
    {stkBase : BitVec 64} {slotOff rateOff stkLen : Nat}
    {stkBs : List (BitVec 8)} {stkIdx : Nat}
    (hSlotOff : slotOff + 544 ≤ stkLen) (hRateOff : rateOff + 24 ≤ stkLen)
    (hDisj : slotOff + 544 ≤ rateOff ∨ rateOff + 24 ≤ slotOff)
    (hStkLen : stkBs.length = stkLen) (hStkLen64 : stkLen ≤ 2 ^ 64)
    {rs : RegEnv} {nodes : List RejNode} {n : RejNode}
    (hChk : checkRejNodes fn exitBid exitEnv nodes = true)
    (hLive : ∀ n' ∈ nodes, n'.stage ≤ 16 ∧ ∀ v ∈ n'.envIn, v.isLive = true)
    (hMem : n ∈ nodes) {acc : Nat} {hws : List (BitVec 16)} {m : BufMem}
    (hAz : n.accIsZero = true → acc = 0) (hAccLe : acc ≤ n.stage)
    (hPendLe : n.pend.isSome = true → acc + 1 ≤ n.stage)
    (hHwsLen : hws.length = 272)
    (hSlot : (stkBs.drop slotOff).take 544 = packHalfwordsLE hws)
    (hStkAt : m[stkIdx]? = some (.init stkBase .full stkBs))
    (hCont : ∀ stkBsFinal : List (BitVec 8),
      stkBsFinal.length = stkLen →
      (stkBsFinal.drop slotOff).take 544 =
        packHalfwordsLE (rejWriteCandidates
          (rejWritePend hws (sampled + acc) ((stkBs.drop rateOff).take 24) n.pend)
          (sampled + acc + (if n.pend.isSome then 1 else 0))
          (rejCandsFrom ((stkBs.drop rateOff).take 24) n.stage)) →
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → stkBsFinal[i]? = stkBs[i]?) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop exitBid
        (exitEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
          (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24)
          (acc + (if n.pend.isSome then 1 else 0) +
            (rejCandsFrom ((stkBs.drop rateOff).take 24) n.stage).length)))
        rs (m.set stkIdx (.init stkBase .full stkBsFinal)) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop n.bid
      (n.envIn.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
        (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24) acc))
      rs m arm64BufRawSem :=
  bufReaches_rejNodes_core hSamp hSlotOff hStkLen64 (fun _ => hDisj)
    nodes ((checkRejNodesFast_eq fn exitBid exitEnv nodes).symm.trans hChk) hLive n hMem acc hws stkBs stkBs m hAz hAccLe hPendLe hHwsLen hStkLen
    (by omega) (by omega) (fun _ => ⟨rfl, rfl⟩) hSlot hStkAt hStkAt hCont

private theorem buildRejRankTrie_spec :
    ∀ (bids : List BlockId) (idx : Nat) (t rank : NatTrie Nat),
      buildRejRankTrie bids idx t = some rank →
      (∀ b r, t.get? b = some r → r < idx) →
      (∀ b r, rank.get? b = some r → (idx ≤ r → r < idx + bids.length)) ∧
      (∀ (b : BlockId) (r : Nat), rank.get? b = some r → t.get? b = none → idx ≤ r) ∧
      (∀ (j : Nat) (hj : j < bids.length), rank.get? bids[j] = some (idx + j)) ∧
      (∀ b1 b2 r, rank.get? b1 = some r → rank.get? b2 = some r → idx ≤ r → b1 = b2)
  | [], idx, t, rank, hBuild, hLt => by
      simp only [buildRejRankTrie, Option.some.injEq] at hBuild; subst hBuild
      refine ⟨fun b r hr hGe => absurd (hLt b r hr) (by omega),
              fun b r hr hNone => (by rw [hr] at hNone; cases hNone),
              fun _ hj => absurd hj (Nat.not_lt_zero _),
              fun b1 b2 r hr1 _ hGe => absurd (hLt b1 r hr1) (by omega)⟩
  | bid :: rest, idx, t, rank, hBuild, hLt => by
      dsimp only [buildRejRankTrie] at hBuild
      rw [natTrieGetD_eq] at hBuild
      cases hGet : t.get? bid with
      | some _ => rw [hGet] at hBuild; cases hBuild
      | none =>
        rw [hGet] at hBuild; dsimp only at hBuild
        rw [natTrieSetD_eq] at hBuild
        have hBuild' : buildRejRankTrie rest (idx + 1) (t.set bid (some idx)) = some rank := by
          cases hS : t.set bid (some idx) <;> (rw [hS] at hBuild; exact hBuild)
        have hLt' : ∀ b r, (t.set bid (some idx)).get? b = some r → r < idx + 1 := fun b r hr => by
          rw [NatTrie.get?_set] at hr
          split at hr
          · simp only [Option.some.injEq] at hr; omega
          · have := hLt b r hr; omega
        have hPres : ∀ b r, (t.set bid (some idx)).get? b = some r → rank.get? b = some r := by
          clear hLt hLt'
          suffices ∀ (xs : List BlockId) (k : Nat) (u v : NatTrie Nat),
              buildRejRankTrie xs k u = some v → ∀ b r, u.get? b = some r → v.get? b = some r from
            this rest (idx + 1) (t.set bid (some idx)) rank hBuild'
          intro xs; induction xs with
          | nil => intro k u v h; dsimp only [buildRejRankTrie] at h; cases h; exact fun _ _ hr => hr
          | cons x tl ih =>
            intro k u v h b r hr
            dsimp only [buildRejRankTrie] at h
            rw [natTrieGetD_eq] at h
            cases hU : u.get? x with
            | some _ => rw [hU] at h; cases h
            | none =>
              rw [hU] at h; dsimp only at h; rw [natTrieSetD_eq] at h
              have h' : buildRejRankTrie tl (k + 1) (u.set x (some k)) = some v := by
                cases hS : u.set x (some k) <;> (rw [hS] at h; exact h)
              refine ih (k + 1) (u.set x (some k)) v h' b r ?_
              rw [NatTrie.get?_set]
              split
              · subst_vars; rw [hr] at hU; cases hU
              · exact hr
        obtain ⟨hBound, hNew, hAt, hInj⟩ := buildRejRankTrie_spec rest (idx + 1) (t.set bid (some idx)) rank hBuild' hLt'
        have hBidRank : rank.get? bid = some idx := hPres bid idx (by rw [NatTrie.get?_set]; simp)
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro b r hr hGe
          by_cases hEq : b = bid
          · subst hEq; rw [hBidRank] at hr; simp only [Option.some.injEq] at hr; simp; omega
          · have hGe1 : idx + 1 ≤ r := by
              cases hT : (t.set bid (some idx)).get? b with
              | none => exact hNew b r hr hT
              | some r0 =>
                simp only [NatTrie.get?_set, hEq, ↓reduceIte] at hT
                have := hPres b r0 (by simp only [NatTrie.get?_set, hEq, ↓reduceIte]; exact hT)
                rw [this] at hr; simp only [Option.some.injEq] at hr; subst hr
                have := hLt b r0 hT; omega
            have := hBound b r hr hGe1; simp; omega
        · intro b r hr hNone
          by_cases hEq : b = bid
          · subst hEq; rw [hBidRank] at hr; simp only [Option.some.injEq] at hr; omega
          · have hNone' : (t.set bid (some idx)).get? b = none := by simp only [NatTrie.get?_set, hEq, ↓reduceIte]; exact hNone
            have := hNew b r hr hNone'; omega
        · intro j hj
          cases j with
          | zero => simpa using hBidRank
          | succ j' =>
            have := hAt j' (by simpa using hj)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
        · intro b1 b2 r hr1 hr2 hGe
          by_cases hEqR : r = idx
          · subst r
            have hIsBid : ∀ b, rank.get? b = some idx → b = bid := fun b hrb => by
              by_contra hNe
              cases hT : (t.set bid (some idx)).get? b with
              | none => have := hNew b idx hrb hT; omega
              | some r0 =>
                simp only [NatTrie.get?_set, hNe, ↓reduceIte] at hT
                have := hPres b r0 (by simp only [NatTrie.get?_set, hNe, ↓reduceIte]; exact hT)
                rw [this] at hrb; simp only [Option.some.injEq] at hrb; subst hrb
                have := hLt b r0 hT; omega
            rw [hIsBid b1 hr1, hIsBid b2 hr2]
          · exact hInj b1 b2 r hr1 hr2 (by omega)

private theorem checkRejTopoStep_sound (fn : V4Fn) (exitBid : BlockId) (exitEnv : List RVal)
    (rank : NatTrie Nat) (idx : Nat) (known known' : NatTrie RejNode) (bid : BlockId)
    (hStep : checkRejTopoStep (idxTreeOfList fn.blocks) exitBid exitEnv rank idx known bid = some known') :
    (∀ b n, known.get? b = some n → known'.get? b = some n) ∧
    (∀ node, known.get? bid = some node →
      node.stage ≤ 16 ∧ (∀ v ∈ node.envIn, v.isLive = true) ∧
      ∀ restNodes : List RejNode,
        (∀ b r n, rank.get? b = some r → idx + 1 ≤ r → known'.get? b = some n → n ∈ restNodes) →
        checkRejNodeFast (idxTreeOfList fn.blocks) exitBid exitEnv node restNodes = true) := by
  unfold checkRejTopoStep at hStep
  simp only [natTrieGetD_eq] at hStep
  cases hKB : known.get? bid with
  | none =>
    rw [hKB] at hStep; cases hStep
    exact ⟨fun _ _ h => h, fun _ h => by cases h⟩
  | some node =>
    rw [hKB] at hStep; dsimp only at hStep
    rw [rValListAllLive_eq] at hStep
    cases hHdrB : (Nat.beq node.bid bid && Nat.ble node.stage 16 && node.envIn.all RVal.isLive) with
    | false => rw [hHdrB] at hStep; cases hStep
    | true =>
      rw [hHdrB] at hStep; dsimp only at hStep
      have hHdr : Nat.beq node.bid bid = true ∧ Nat.ble node.stage 16 = true ∧ node.envIn.all RVal.isLive = true := by
        simp only [Bool.and_eq_true] at hHdrB; exact ⟨hHdrB.1.1, hHdrB.1.2, hHdrB.2⟩
      rcases hHdr with ⟨hNodeBidEq, hStLe, hEnvLive⟩
      have hNodeBid : node.bid = bid := Nat.eq_of_beq_eq_true hNodeBidEq
      have hNodeLive : node.stage ≤ 16 ∧ ∀ v ∈ node.envIn, v.isLive = true :=
        ⟨Nat.le_of_ble_eq_true hStLe, List.all_eq_true.mp hEnvLive⟩
      cases hBlk : (idxTreeOfList fn.blocks).get? bid with
      | none => rw [hBlk] at hStep; cases hStep
      | some blk =>
        rw [hBlk] at hStep; dsimp only at hStep
        rw [simRejOpsFromArgs_eq] at hStep
        cases hSim : simRejOpsFast node.accIsZero blk.ops (ChunkEnv.ofArgs node.envIn) with
        | none => rw [hSim] at hStep; cases hStep
        | some res =>
          rw [hSim] at hStep; rcases res with ⟨envOut, sts⟩; dsimp only at hStep
          have hBlkN : (idxTreeOfList fn.blocks).get? node.bid = some blk := hNodeBid ▸ hBlk
          have hDelta : (match node.pend with | some _ => 1 | none => 0) = (if node.pend.isSome then 1 else 0) := by
            cases node.pend <;> rfl
          have hWrap : (∀ b n, known.get? b = some n → known'.get? b = some n) ∧
              (∀ restNodes : List RejNode,
                (∀ b r n, rank.get? b = some r → idx + 1 ≤ r → known'.get? b = some n → n ∈ restNodes) →
                checkRejNodeFast (idxTreeOfList fn.blocks) exitBid exitEnv node restNodes = true) →
              (∀ b n, known.get? b = some n → known'.get? b = some n) ∧
              (∀ node', some node = some node' →
                node'.stage ≤ 16 ∧ (∀ v ∈ node'.envIn, v.isLive = true) ∧
                ∀ restNodes : List RejNode,
                  (∀ b r n, rank.get? b = some r → idx + 1 ≤ r → known'.get? b = some n → n ∈ restNodes) →
                  checkRejNodeFast (idxTreeOfList fn.blocks) exitBid exitEnv node' restNodes = true) := fun ⟨hP, hC⟩ =>
            ⟨hP, fun node' hEq => by cases hEq; exact ⟨hNodeLive.1, hNodeLive.2, hC⟩⟩
          apply hWrap
          cases hTerm : blk.term with
          | br tgt argIdxs =>
            rw [hTerm] at hStep; dsimp only at hStep
            cases hExit : Nat.beq tgt exitBid with
            | true =>
              rw [hExit] at hStep; dsimp only at hStep
              rw [hDelta] at hStep
              cases hOk : (Nat.beq node.stage 16 && checkRejStoresFast node.accIsZero node.pend sts &&
                  rArgsCompatEnv node.accIsZero (if node.pend.isSome then 1 else 0) envOut argIdxs exitEnv) with
              | false => rw [hOk] at hStep; cases hStep
              | true =>
                rw [hOk] at hStep; cases hStep
                refine ⟨fun _ _ h => h, fun restNodes _ => ?_⟩
                unfold checkRejNodeFast; simp only [hBlkN, hSim, hTerm, hExit, ↓reduceIte]; exact hOk
            | false =>
              rw [hExit] at hStep; dsimp only at hStep
              cases hRankT : rank.get? tgt with
              | none => rw [hRankT] at hStep; cases hStep
              | some rT =>
                rw [hRankT] at hStep; dsimp only at hStep
                cases hBlt : Nat.blt idx rT with
                | false => rw [hBlt] at hStep; cases hStep
                | true =>
                  rw [hBlt] at hStep; dsimp only at hStep
                  have hIdxLtR : idx + 1 ≤ rT := Nat.le_of_ble_eq_true hBlt
                  cases hKT : known.get? tgt with
                  | some n' =>
                    rw [hKT] at hStep; dsimp only at hStep
                    rw [hDelta] at hStep
                    cases hOk : ((checkRejStoresFast node.accIsZero node.pend sts &&
                        Nat.beq n'.bid tgt && Nat.beq n'.stage node.stage && n'.pend.isNone &&
                        (!n'.accIsZero || (node.accIsZero && node.pend.isNone)) &&
                        rArgsCompatEnv node.accIsZero (if node.pend.isSome then 1 else 0) envOut argIdxs n'.envIn) ||
                      (sts.isEmpty &&
                        Nat.beq n'.bid tgt && Nat.beq n'.stage node.stage && optNatBeq n'.pend node.pend &&
                        (!n'.accIsZero || node.accIsZero) &&
                        rArgsCompatEnv node.accIsZero 0 envOut argIdxs n'.envIn)) with
                    | false => rw [hOk] at hStep; cases hStep
                    | true =>
                      rw [hOk] at hStep; cases hStep
                      refine ⟨fun _ _ h => h, fun restNodes hMemR => ?_⟩
                      have hn'Mem : n' ∈ restNodes := hMemR tgt rT n' hRankT hIdxLtR hKT
                      unfold checkRejNodeFast
                      simp only [hBlkN, hSim, hTerm, hExit, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
                      rcases Bool.or_eq_true _ _ |>.mp hOk with h1 | h2
                      · left
                        have h1' := (Bool.and_eq_true _ _).mp h1; have h2' := (Bool.and_eq_true _ _).mp h1'.1
                        have h3' := (Bool.and_eq_true _ _).mp h2'.1; have h4' := (Bool.and_eq_true _ _).mp h3'.1
                        have h5' := (Bool.and_eq_true _ _).mp h4'.1
                        refine (Bool.and_eq_true _ _).mpr ⟨h5'.1, List.any_eq_true.mpr ⟨n', hn'Mem, ?_⟩⟩
                        simp only [h5'.2, h4'.2, h3'.2, h2'.2, h1'.2, Bool.and_self]
                      · right
                        have h1' := (Bool.and_eq_true _ _).mp h2; have h2' := (Bool.and_eq_true _ _).mp h1'.1
                        have h3' := (Bool.and_eq_true _ _).mp h2'.1; have h4' := (Bool.and_eq_true _ _).mp h3'.1
                        have h5' := (Bool.and_eq_true _ _).mp h4'.1
                        refine (Bool.and_eq_true _ _).mpr ⟨h5'.1, List.any_eq_true.mpr ⟨n', hn'Mem, ?_⟩⟩
                        simp only [h5'.2, h4'.2, h3'.2, h2'.2, h1'.2, Bool.and_self]
                  | none =>
                    rw [hKT] at hStep; dsimp only at hStep
                    cases hDefer : (sts.isEmpty && node.pend.isSome) with
                    | true =>
                      rw [hDefer] at hStep; dsimp only at hStep
                      rw [buildUnshiftArgsD_zero_eq node.accIsZero] at hStep
                      have hDefer' := (Bool.and_eq_true _ _).mp hDefer
                      let out := argIdxs.map fun i => envOut.getD i .dead
                      cases hCompat : rArgsCompatEnv node.accIsZero 0 envOut argIdxs out with
                      | false => simp only [out, hCompat, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
                      | true =>
                        simp only [out, hCompat, ↓reduceIte] at hStep
                        rw [natTrieSetD_eq] at hStep
                        let n' : RejNode :=
                          { bid := tgt, envIn := out, stage := node.stage, pend := node.pend, accIsZero := node.accIsZero }
                        have hEqK : known.set tgt (some n') = known' := by
                          cases hS : known.set tgt (some n') <;> (rw [hS] at hStep; exact Option.some.inj hStep)
                        subst hEqK
                        refine ⟨fun b n hK => ?_, fun restNodes hMemR => ?_⟩
                        · have hNeT : b ≠ tgt := fun h => by subst h; rw [hKT] at hK; cases hK
                          simp only [NatTrie.get?_set, hNeT, ↓reduceIte]; exact hK
                        · have hn'Mem : n' ∈ restNodes := hMemR tgt rT n' hRankT hIdxLtR (by rw [NatTrie.get?_set]; simp [n', out])
                          unfold checkRejNodeFast
                          simp only [hBlkN, hSim, hTerm, hExit, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
                          right; refine ⟨hDefer'.1, List.any_eq_true.mpr ⟨n', hn'Mem, ?_⟩⟩
                          have hOptSelf : optNatBeq node.pend node.pend = true := by cases node.pend <;> simp [optNatBeq]
                          have hAzSelf : (!node.accIsZero || node.accIsZero) = true := by cases node.accIsZero <;> rfl
                          simpa [n', out, hOptSelf, hAzSelf] using hCompat
                    | false =>
                      rw [hDefer] at hStep; dsimp only at hStep
                      cases hStOk : checkRejStoresFast node.accIsZero node.pend sts with
                      | false => rw [hStOk] at hStep; cases hStep
                      | true =>
                        rw [hStOk] at hStep; dsimp only at hStep
                        rw [buildUnshiftArgsD_eq node.accIsZero] at hStep
                        simp only [hDelta] at hStep
                        let delta := if node.pend.isSome then 1 else 0
                        let out := argIdxs.map fun i => (envOut.getD i .dead).unshiftAcc delta
                        cases hCompat : rArgsCompatEnv node.accIsZero delta envOut argIdxs out with
                        | false => simp only [delta, out, hCompat, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
                        | true =>
                          simp only [delta, out, hCompat, ↓reduceIte] at hStep
                          rw [natTrieSetD_eq] at hStep
                          let n' : RejNode :=
                            { bid := tgt, envIn := out, stage := node.stage, pend := none, accIsZero := false }
                          have hEqK : known.set tgt (some n') = known' := by
                            cases hS : known.set tgt (some n') <;> (rw [hS] at hStep; exact Option.some.inj hStep)
                          subst hEqK
                          refine ⟨fun b n hK => ?_, fun restNodes hMemR => ?_⟩
                          · have hNeT : b ≠ tgt := fun h => by subst h; rw [hKT] at hK; cases hK
                            simp only [NatTrie.get?_set, hNeT, ↓reduceIte]; exact hK
                          · have hn'Mem : n' ∈ restNodes := hMemR tgt rT n' hRankT hIdxLtR (by rw [NatTrie.get?_set]; simp [n', delta, out])
                            unfold checkRejNodeFast
                            simp only [hBlkN, hSim, hTerm, hExit, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
                            left; refine ⟨hStOk, List.any_eq_true.mpr ⟨n', hn'Mem, ?_⟩⟩
                            simpa [n', delta, out] using hCompat
          | condBr cIdx tBid tArgs fBid fArgs =>
            rw [hTerm] at hStep; dsimp only at hStep
            cases hStGuard : (Nat.blt node.stage 16 && checkRejStoresFast node.accIsZero node.pend sts) with
            | false => rw [hStGuard] at hStep; cases hStep
            | true =>
              rw [hStGuard] at hStep; dsimp only at hStep
              have hAzEq : (match node.accIsZero with | true => node.pend.isNone | false => false) = (node.accIsZero && node.pend.isNone) := by
                cases node.accIsZero <;> rfl
              rw [hAzEq] at hStep
              have hPair : ∀ (accBid : BlockId) (accArgs : List VarId) (rejBid : BlockId) (rejArgs : List VarId),
                  let delta := match node.pend with | some _ => 1 | none => 0
                  let azAllow (n' : RejNode) : Bool := !n'.accIsZero || (node.accIsZero && node.pend.isNone)
                  let az' := node.accIsZero && node.pend.isNone
                  let nextStage := Nat.succ node.stage
                  (match rank.get? accBid with
                  | none => none
                  | some rA =>
                    match Nat.blt idx rA with
                    | false => none
                    | true =>
                      let stepAcc : Option (NatTrie RejNode) :=
                        match known.get? accBid with
                        | some n' =>
                          match Nat.beq n'.bid accBid && Nat.beq n'.stage nextStage &&
                                optNatBeq n'.pend (some node.stage) && azAllow n' &&
                                rArgsCompatEnv node.accIsZero delta envOut accArgs n'.envIn with
                          | true => some known
                          | false => none
                        | none =>
                          match buildUnshiftArgsD delta envOut accArgs with
                          | none => none
                          | some accOut =>
                            let nAcc : RejNode :=
                              { bid := accBid, envIn := accOut, stage := nextStage, pend := some node.stage, accIsZero := az' }
                            match natTrieSetD known accBid (some nAcc) with
                            | .empty => some .empty
                            | .node v lo hi => some (.node v lo hi)
                      match stepAcc with
                      | none => none
                      | some known1 =>
                        match Nat.beq rejBid exitBid with
                        | true =>
                          match Nat.beq node.stage 15 && rArgsCompatEnv node.accIsZero delta envOut rejArgs exitEnv with
                          | true => some known1
                          | false => none
                        | false =>
                          match rank.get? rejBid with
                          | none => none
                          | some rR =>
                            match Nat.blt idx rR with
                            | false => none
                            | true =>
                              match known1.get? rejBid with
                              | some n' =>
                                match Nat.beq n'.bid rejBid && Nat.beq n'.stage nextStage && n'.pend.isNone &&
                                      azAllow n' && rArgsCompatEnv node.accIsZero delta envOut rejArgs n'.envIn with
                                | true => some known1
                                | false => none
                              | none =>
                                match buildUnshiftArgsD delta envOut rejArgs with
                                | none => none
                                | some rejOut =>
                                  let nRej : RejNode :=
                                    { bid := rejBid, envIn := rejOut, stage := nextStage, pend := none, accIsZero := az' }
                                  match natTrieSetD known1 rejBid (some nRej) with
                                  | .empty => some .empty
                                  | .node v lo hi => some (.node v lo hi)) = some known' →
                  (∀ b n, known.get? b = some n → known'.get? b = some n) ∧
                  ∀ restNodes : List RejNode,
                    (∀ b r n, rank.get? b = some r → idx + 1 ≤ r → known'.get? b = some n → n ∈ restNodes) →
                    (restNodes.any fun n' =>
                      Nat.beq n'.bid accBid && Nat.beq n'.stage (node.stage + 1) && optNatBeq n'.pend (some node.stage) &&
                      azAllow n' && rArgsCompatEnv node.accIsZero (if node.pend.isSome then 1 else 0) envOut accArgs n'.envIn) = true ∧
                    (if Nat.beq rejBid exitBid then
                      Nat.beq node.stage 15 && rArgsCompatEnv node.accIsZero (if node.pend.isSome then 1 else 0) envOut rejArgs exitEnv
                    else
                      restNodes.any fun n' =>
                        Nat.beq n'.bid rejBid && Nat.beq n'.stage (node.stage + 1) && n'.pend.isNone &&
                        azAllow n' && rArgsCompatEnv node.accIsZero (if node.pend.isSome then 1 else 0) envOut rejArgs n'.envIn) = true := by
                intro accBid accArgs rejBid rejArgs delta azAllow az' nextStage hP
                have hDelta' : delta = (if node.pend.isSome then 1 else 0) := hDelta
                cases hRA : rank.get? accBid with
                | none => rw [hRA] at hP; cases hP
                | some rA =>
                  rw [hRA] at hP; dsimp only at hP
                  cases hBltA : Nat.blt idx rA with
                  | false => rw [hBltA] at hP; cases hP
                  | true =>
                    rw [hBltA] at hP; dsimp only at hP
                    have hIdxLtA : idx + 1 ≤ rA := Nat.le_of_ble_eq_true hBltA
                    have hStep1 : ∃ (known1 : NatTrie RejNode) (nAcc : RejNode),
                        (∀ b n, known.get? b = some n → known1.get? b = some n) ∧
                        known1.get? accBid = some nAcc ∧
                        (Nat.beq nAcc.bid accBid && Nat.beq nAcc.stage (node.stage + 1) &&
                          optNatBeq nAcc.pend (some node.stage) && azAllow nAcc &&
                          rArgsCompatEnv node.accIsZero (if node.pend.isSome then 1 else 0) envOut accArgs nAcc.envIn) = true ∧
                        (match Nat.beq rejBid exitBid with
                        | true =>
                          match Nat.beq node.stage 15 && rArgsCompatEnv node.accIsZero delta envOut rejArgs exitEnv with
                          | true => some known1
                          | false => none
                        | false =>
                          match rank.get? rejBid with
                          | none => none
                          | some rR =>
                            match Nat.blt idx rR with
                            | false => none
                            | true =>
                              match known1.get? rejBid with
                              | some n' =>
                                match Nat.beq n'.bid rejBid && Nat.beq n'.stage nextStage && n'.pend.isNone &&
                                      azAllow n' && rArgsCompatEnv node.accIsZero delta envOut rejArgs n'.envIn with
                                | true => some known1
                                | false => none
                              | none =>
                                match buildUnshiftArgsD delta envOut rejArgs with
                                | none => none
                                | some rejOut =>
                                  let nRej : RejNode :=
                                    { bid := rejBid, envIn := rejOut, stage := nextStage, pend := none, accIsZero := az' }
                                  match natTrieSetD known1 rejBid (some nRej) with
                                  | .empty => some .empty
                                  | .node v lo hi => some (.node v lo hi)) = some known' := by
                      cases hKA : known.get? accBid with
                      | some n' =>
                        rw [hKA] at hP; dsimp only at hP
                        cases hOkA : (Nat.beq n'.bid accBid && Nat.beq n'.stage nextStage &&
                            optNatBeq n'.pend (some node.stage) && azAllow n' &&
                            rArgsCompatEnv node.accIsZero delta envOut accArgs n'.envIn) with
                        | false => rw [hOkA] at hP; cases hP
                        | true =>
                          rw [hOkA] at hP; dsimp only at hP
                          exact ⟨known, n', fun _ _ h => h, hKA, by simpa only [hDelta'] using hOkA, hP⟩
                      | none =>
                        rw [hKA] at hP; dsimp only at hP
                        rw [buildUnshiftArgsD_eq node.accIsZero] at hP
                        let accOut := accArgs.map fun i => (envOut.getD i .dead).unshiftAcc delta
                        cases hCompA : rArgsCompatEnv node.accIsZero delta envOut accArgs accOut with
                        | false => simp only [accOut, hCompA, Bool.false_eq_true, ↓reduceIte] at hP; cases hP
                        | true =>
                          simp only [accOut, hCompA, ↓reduceIte] at hP
                          rw [natTrieSetD_eq] at hP
                          let nAcc : RejNode :=
                            { bid := accBid, envIn := accOut, stage := nextStage, pend := some node.stage, accIsZero := az' }
                          have hP' : (match Nat.beq rejBid exitBid with
                            | true =>
                              match Nat.beq node.stage 15 && rArgsCompatEnv node.accIsZero delta envOut rejArgs exitEnv with
                              | true => some (known.set accBid (some nAcc))
                              | false => none
                            | false =>
                              match rank.get? rejBid with
                              | none => none
                              | some rR =>
                                match Nat.blt idx rR with
                                | false => none
                                | true =>
                                  match (known.set accBid (some nAcc)).get? rejBid with
                                  | some n' =>
                                    match Nat.beq n'.bid rejBid && Nat.beq n'.stage nextStage && n'.pend.isNone &&
                                          azAllow n' && rArgsCompatEnv node.accIsZero delta envOut rejArgs n'.envIn with
                                    | true => some (known.set accBid (some nAcc))
                                    | false => none
                                  | none =>
                                    match buildUnshiftArgsD delta envOut rejArgs with
                                    | none => none
                                    | some rejOut =>
                                      let nRej : RejNode :=
                                        { bid := rejBid, envIn := rejOut, stage := nextStage, pend := none, accIsZero := az' }
                                      match natTrieSetD (known.set accBid (some nAcc)) rejBid (some nRej) with
                                      | .empty => some .empty
                                      | .node v lo hi => some (.node v lo hi)) = some known' := by
                            cases hS : known.set accBid (some nAcc) <;> (rw [hS] at hP; exact hP)
                          refine ⟨known.set accBid (some nAcc), nAcc, ?_, by rw [NatTrie.get?_set]; simp, ?_, hP'⟩
                          · intro b n hK
                            have hNe : b ≠ accBid := fun h => by subst h; rw [hKA] at hK; cases hK
                            simp only [NatTrie.get?_set, hNe, ↓reduceIte]; exact hK
                          · have hAzOk : azAllow nAcc = true := by
                              dsimp only [azAllow, nAcc, az']; cases node.accIsZero <;> cases node.pend <;> rfl
                            simp only [nAcc, nextStage, Nat.beq_refl, optNatBeq, hAzOk, Bool.true_and, ← hDelta']
                            exact hCompA
                    rcases hStep1 with ⟨known1, nAcc, hPres1, hK1Acc, hOkAcc, hP2⟩
                    cases hRejEx : Nat.beq rejBid exitBid with
                    | true =>
                      rw [hRejEx] at hP2; dsimp only at hP2
                      cases hOkR : (Nat.beq node.stage 15 && rArgsCompatEnv node.accIsZero delta envOut rejArgs exitEnv) with
                      | false => rw [hOkR] at hP2; cases hP2
                      | true =>
                        rw [hOkR] at hP2; cases hP2
                        refine ⟨hPres1, fun restNodes hMemR =>
                          ⟨List.any_eq_true.mpr ⟨nAcc, hMemR accBid rA nAcc hRA hIdxLtA hK1Acc, hOkAcc⟩, ?_⟩⟩
                        simp only [↓reduceIte, ← hDelta']; exact hOkR
                    | false =>
                      rw [hRejEx] at hP2; dsimp only at hP2
                      cases hRR : rank.get? rejBid with
                      | none => rw [hRR] at hP2; cases hP2
                      | some rR =>
                        rw [hRR] at hP2; dsimp only at hP2
                        cases hBltR : Nat.blt idx rR with
                        | false => rw [hBltR] at hP2; cases hP2
                        | true =>
                          rw [hBltR] at hP2; dsimp only at hP2
                          have hIdxLtR : idx + 1 ≤ rR := Nat.le_of_ble_eq_true hBltR
                          cases hKR : known1.get? rejBid with
                          | some n' =>
                            rw [hKR] at hP2; dsimp only at hP2
                            cases hOkR : (Nat.beq n'.bid rejBid && Nat.beq n'.stage nextStage && n'.pend.isNone &&
                                azAllow n' && rArgsCompatEnv node.accIsZero delta envOut rejArgs n'.envIn) with
                            | false => rw [hOkR] at hP2; cases hP2
                            | true =>
                              rw [hOkR] at hP2; cases hP2
                              refine ⟨hPres1, fun restNodes hMemR =>
                                ⟨List.any_eq_true.mpr ⟨nAcc, hMemR accBid rA nAcc hRA hIdxLtA hK1Acc, hOkAcc⟩, ?_⟩⟩
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              exact List.any_eq_true.mpr ⟨n', hMemR rejBid rR n' hRR hIdxLtR hKR, by simpa only [hDelta'] using hOkR⟩
                          | none =>
                            rw [hKR] at hP2; dsimp only at hP2
                            rw [buildUnshiftArgsD_eq node.accIsZero] at hP2
                            let rejOut := rejArgs.map fun i => (envOut.getD i .dead).unshiftAcc delta
                            cases hCompR : rArgsCompatEnv node.accIsZero delta envOut rejArgs rejOut with
                            | false => simp only [rejOut, hCompR, Bool.false_eq_true, ↓reduceIte] at hP2; cases hP2
                            | true =>
                              simp only [rejOut, hCompR, ↓reduceIte] at hP2
                              rw [natTrieSetD_eq] at hP2
                              let nRej : RejNode :=
                                { bid := rejBid, envIn := rejOut, stage := nextStage, pend := none, accIsZero := az' }
                              have hEqK2 : known1.set rejBid (some nRej) = known' := by
                                cases hS : known1.set rejBid (some nRej) <;> (rw [hS] at hP2; exact Option.some.inj hP2)
                              subst hEqK2
                              have hPres2 : ∀ b n, known1.get? b = some n → (known1.set rejBid (some nRej)).get? b = some n := fun b n hK => by
                                have hNe : b ≠ rejBid := fun h => by subst h; rw [hKR] at hK; cases hK
                                simp only [NatTrie.get?_set, hNe, ↓reduceIte]; exact hK
                              have hAzOk : azAllow nRej = true := by
                                dsimp only [azAllow, nRej, az']; cases node.accIsZero <;> cases node.pend <;> rfl
                              refine ⟨fun b n hK => hPres2 b n (hPres1 b n hK), fun restNodes hMemR =>
                                ⟨List.any_eq_true.mpr ⟨nAcc, hMemR accBid rA nAcc hRA hIdxLtA (hPres2 accBid nAcc hK1Acc), hOkAcc⟩, ?_⟩⟩
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              exact List.any_eq_true.mpr ⟨nRej, hMemR rejBid rR nRej hRR hIdxLtR (by rw [NatTrie.get?_set]; simp [nRej, rejOut]),
                                by simp only [nRej, nextStage, Nat.beq_refl, Option.isNone_none, hAzOk, Bool.true_and, ← hDelta']; exact hCompR⟩
              cases hC : envOut.getD cIdx .dead with
              | cLt c =>
                rw [hC] at hStep; dsimp only at hStep
                cases hCEq : Nat.beq c node.stage with
                | false => rw [hCEq] at hStep; cases hStep
                | true =>
                  rw [hCEq] at hStep
                  obtain ⟨hPres, hOk⟩ := hPair tBid tArgs fBid fArgs hStep
                  refine ⟨hPres, fun restNodes hMemR => ?_⟩
                  obtain ⟨hAccOk, hRejOk⟩ := hOk restNodes hMemR
                  unfold checkRejNodeFast
                  simp only [hBlkN, hSim, hTerm, hStGuard, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    hC, hCEq, hAccOk, hRejOk, Bool.and_self]
              | cGe c =>
                rw [hC] at hStep; dsimp only at hStep
                cases hCEq : Nat.beq c node.stage with
                | false => rw [hCEq] at hStep; cases hStep
                | true =>
                  rw [hCEq] at hStep
                  obtain ⟨hPres, hOk⟩ := hPair fBid fArgs tBid tArgs hStep
                  refine ⟨hPres, fun restNodes hMemR => ?_⟩
                  obtain ⟨hAccOk, hRejOk⟩ := hOk restNodes hMemR
                  unfold checkRejNodeFast
                  simp only [hBlkN, hSim, hTerm, hStGuard, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    hC, hCEq, hAccOk, hRejOk, Bool.and_self]
              | _ => rw [hC] at hStep; cases hStep
          | _ => rw [hTerm] at hStep; cases hStep

private theorem checkRejTopoLoop_sound (fn : V4Fn) (exitBid : BlockId) (exitEnv : List RVal)
    (rank : NatTrie Nat) :
    ∀ (bids : List BlockId) (idx : Nat) (known : NatTrie RejNode),
      (∀ b r, rank.get? b = some r → idx ≤ r → r < idx + bids.length) →
      (∀ (j : Nat) (hj : j < bids.length), rank.get? bids[j] = some (idx + j)) →
      (∀ b1 b2 r, rank.get? b1 = some r → rank.get? b2 = some r → idx ≤ r → b1 = b2) →
      checkRejTopoLoop (idxTreeOfList fn.blocks) exitBid exitEnv rank bids idx known = true →
      ∃ nodes : List RejNode,
        (∀ n ∈ nodes, n.stage ≤ 16 ∧ ∀ v ∈ n.envIn, v.isLive = true) ∧
        checkRejNodesFast (idxTreeOfList fn.blocks) exitBid exitEnv nodes = true ∧
        (∀ b r n, rank.get? b = some r → idx ≤ r → known.get? b = some n → n ∈ nodes)
  | [], idx, known, hBound, _, _, _ =>
      ⟨[], (fun _ h => by cases h), rfl, fun b r _ hr hGe => by have := hBound b r hr hGe; simp at this; omega⟩
  | bid :: rest, idx, known, hBound, hAt, hInj, hChk => by
      have hBidRank : rank.get? bid = some idx := by simpa [Nat.add_zero] using hAt 0 (Nat.zero_lt_succ _)
      have hBound' : ∀ b r, rank.get? b = some r → idx + 1 ≤ r → r < idx + 1 + rest.length := fun b r hr hGe => by
        have := hBound b r hr (by omega); simp at this; omega
      have hAt' : ∀ (j : Nat) (hj : j < rest.length), rank.get? rest[j] = some (idx + 1 + j) := fun j hj => by
        have := hAt (j + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have hInj' : ∀ b1 b2 r, rank.get? b1 = some r → rank.get? b2 = some r → idx + 1 ≤ r → b1 = b2 :=
        fun b1 b2 r h1 h2 hGe => hInj b1 b2 r h1 h2 (by omega)
      have hNeGe : ∀ b r, rank.get? b = some r → b ≠ bid → idx ≤ r → idx + 1 ≤ r := fun b r hr hNe hGe => by
        by_contra hLt; have hEq : r = idx := by omega
        subst r; exact hNe (hInj b bid idx hr hBidRank (Nat.le_refl _))
      dsimp only [checkRejTopoLoop] at hChk
      cases hStep : checkRejTopoStep (idxTreeOfList fn.blocks) exitBid exitEnv rank idx known bid with
      | none => rw [hStep] at hChk; cases hChk
      | some known' =>
        rw [hStep] at hChk; dsimp only at hChk
        obtain ⟨hPres, hNode⟩ := checkRejTopoStep_sound fn exitBid exitEnv rank idx known known' bid hStep
        obtain ⟨restNodes, hLiveR, hNodesR, hMemR⟩ :=
          checkRejTopoLoop_sound fn exitBid exitEnv rank rest (idx + 1) known' hBound' hAt' hInj' hChk
        cases hKB : known.get? bid with
        | none =>
          refine ⟨restNodes, hLiveR, hNodesR, fun b r n hr hGe hK => ?_⟩
          by_cases hEq : b = bid
          · subst hEq; rw [hKB] at hK; cases hK
          · exact hMemR b r n hr (hNeGe b r hr hEq hGe) (hPres b n hK)
        | some node =>
          obtain ⟨hStLe, hEnvLive, hChkN⟩ := hNode node hKB
          refine ⟨node :: restNodes, ?_, ?_, ?_⟩
          · intro n hn; cases hn with | head => exact ⟨hStLe, hEnvLive⟩ | tail _ ht => exact hLiveR n ht
          · simp only [checkRejNodesFast, hChkN restNodes hMemR, hNodesR, Bool.and_self]
          · intro b r n hr hGe hK
            by_cases hEq : b = bid
            · subst hEq; rw [hKB] at hK; cases hK; exact List.Mem.head _
            · exact List.Mem.tail _ (hMemR b r n hr (hNeGe b r hr hEq hGe) (hPres b n hK))

private theorem checkRejTopoFast_sound (fn : V4Fn) (exitBid : BlockId) (exitEnv : List RVal)
    (rank : NatTrie Nat) (bids : List BlockId) (idx : Nat) (known : NatTrie RejNode)
    (hBound : ∀ b r, rank.get? b = some r → idx ≤ r → r < idx + bids.length)
    (hAt : ∀ (j : Nat) (hj : j < bids.length), rank.get? bids[j] = some (idx + j))
    (hInj : ∀ b1 b2 r, rank.get? b1 = some r → rank.get? b2 = some r → idx ≤ r → b1 = b2)
    (hChk : checkRejTopoFast (idxTreeOfList fn.blocks) exitBid exitEnv rank idx known bids = true) :
    ∃ nodes : List RejNode,
      (∀ n ∈ nodes, n.stage ≤ 16 ∧ ∀ v ∈ n.envIn, v.isLive = true) ∧
      checkRejNodesFast (idxTreeOfList fn.blocks) exitBid exitEnv nodes = true ∧
      (∀ b r n, rank.get? b = some r → idx ≤ r → known.get? b = some n → n ∈ nodes) := by
  unfold checkRejTopoFast at hChk
  rw [forceListSpineD_eq, forceNatTrieDeepD_eq] at hChk
  have hChk' : checkRejTopoLoop (idxTreeOfList fn.blocks) exitBid exitEnv rank bids idx known = true := by
    cases hBt : idxTreeOfList fn.blocks <;> (rw [hBt] at hChk; try exact hChk)
    cases hEx : exitEnv <;> (rw [hEx] at hChk; dsimp only at hChk)
    · cases hRk : rank <;> (rw [hRk] at hChk; try exact hChk)
      cases hKn : known <;> (rw [hKn] at hChk; exact hChk)
    · cases hRk : rank <;> (rw [hRk] at hChk; try exact hChk)
      cases hKn : known <;> (rw [hKn] at hChk; exact hChk)
  exact checkRejTopoLoop_sound fn exitBid exitEnv rank bids idx known hBound hAt hInj hChk'

private theorem rejLadderWith_extract {fn : V4Fn} {base exitBid : BlockId}
    {initEnv exitEnv : List RVal} {topoBids : List BlockId}
    (h : checkRejLadderWith fn base exitBid initEnv exitEnv topoBids = true) :
    let n0 : RejNode := { bid := base, envIn := initEnv, stage := 0, pend := none, accIsZero := true }
    ∃ nodes : List RejNode,
      n0 ∈ nodes ∧
      (∀ n' ∈ nodes, n'.stage ≤ 16 ∧ ∀ v ∈ n'.envIn, v.isLive = true) ∧
      checkRejNodes fn exitBid exitEnv nodes = true := by
  unfold checkRejLadderWith at h
  split at h
  · cases h
  · cases hBuild : buildRejRankTrie topoBids 0 NatTrie.empty with
    | none => rw [hBuild] at h; cases h
    | some rank =>
      rw [hBuild] at h; dsimp only at h
      cases hBase : rank.get? base with
      | none => rw [hBase] at h; cases h
      | some r0 =>
        rw [hBase] at h; dsimp only at h
        obtain ⟨hBound, _, hAt, hInj⟩ :=
          buildRejRankTrie_spec topoBids 0 NatTrie.empty rank hBuild (fun b _ hb => by simp [NatTrie.get?] at hb)
        obtain ⟨nodes, hLive, hNodes, hMem⟩ :=
          checkRejTopoFast_sound fn exitBid exitEnv rank topoBids 0
            (NatTrie.empty.set base (some { bid := base, envIn := initEnv, stage := 0, pend := none, accIsZero := true }))
            hBound hAt hInj h
        exact ⟨nodes, hMem base r0 _ hBase (Nat.zero_le _) (by rw [NatTrie.get?_set]; simp), hLive, hNodes⟩

private theorem rejLadder_extract {fn : V4Fn} {base exitBid : BlockId}
    {initEnv exitEnv : List RVal} {nodes : List RejNode}
    (h : (match nodes with
      | n0 :: _ =>
        (n0 == { bid := base, envIn := initEnv, stage := 0, pend := none, accIsZero := true }) &&
        nodes.all (fun n => Nat.ble n.stage 16 && n.envIn.all RVal.isLive) &&
        exitEnv.all RVal.isLive && checkRejNodes fn exitBid exitEnv nodes
      | [] => false) = true) :
    let n0 : RejNode := { bid := base, envIn := initEnv, stage := 0, pend := none, accIsZero := true }
    n0 ∈ nodes ∧
    (∀ n' ∈ nodes, n'.stage ≤ 16 ∧ ∀ v ∈ n'.envIn, v.isLive = true) ∧
    checkRejNodes fn exitBid exitEnv nodes = true := by
  cases nodes with
  | nil => simp at h
  | cons n0 _ =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨rfl, hAll⟩, _⟩, hChk⟩
    exact ⟨List.Mem.head _, fun n' hn' => ⟨(hAll n' hn').1, fun v hv => (hAll n' hn').2 v hv⟩, hChk⟩

/-- One-shot split-buffer `BufReaches` theorem from `checkRejLadder`. -/
theorem bufReaches_rejLadder_of_check
    {fn : V4Fn} {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {base exitBid : BlockId}
    {initEnv exitEnv : List RVal} {fuel : Nat}
    (hLadder : checkRejLadder fn base exitBid initEnv exitEnv fuel = true)
    {passVals : List Val} {sampled : Nat} (hSamp : sampled < 256)
    {polyBase rateBase : BitVec 64} {slotOff rateOff polyLen : Nat}
    {polyBs rateBs : List (BitVec 8)} {polyIdx rateIdx : Nat} (hNeIdx : polyIdx ≠ rateIdx)
    (hSlotOff : slotOff + 544 ≤ polyLen) (hPolyLen : polyBs.length = polyLen)
    (hPolyLen64 : polyLen ≤ 2 ^ 64)
    (hRateLen64 : rateBs.length ≤ 2 ^ 64) (hRateOff : rateOff + 24 ≤ rateBs.length)
    {rs : RegEnv} {hws : List (BitVec 16)} {m : BufMem}
    (hHwsLen : hws.length = 272) (hSlot : (polyBs.drop slotOff).take 544 = packHalfwordsLE hws)
    (hPolyAt : m[polyIdx]? = some (.init polyBase .full polyBs))
    (hRateAt : m[rateIdx]? = some (.init rateBase .full rateBs))
    (hCont : ∀ polyBsFinal : List (BitVec 8),
      polyBsFinal.length = polyLen →
      (polyBsFinal.drop slotOff).take 544 =
        packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 ((rateBs.drop rateOff).take 24))) →
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → polyBsFinal[i]? = polyBs[i]?) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop exitBid
        (exitEnv.map (RVal.denote passVals sampled (polyBase + BitVec.ofNat 64 slotOff)
          (rateBase + BitVec.ofNat 64 rateOff) ((rateBs.drop rateOff).take 24)
          (parseRej12Chunk24 ((rateBs.drop rateOff).take 24)).length))
        rs (m.set polyIdx (.init polyBase .full polyBsFinal)) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop base
      (initEnv.map (RVal.denote passVals sampled (polyBase + BitVec.ofNat 64 slotOff)
        (rateBase + BitVec.ofNat 64 rateOff) ((rateBs.drop rateOff).take 24) 0))
      rs m arm64BufRawSem := by
  obtain ⟨hMem, hLive, hChk⟩ := rejLadder_extract hLadder
  refine bufReaches_rejNodes_of_check hSamp hNeIdx hSlotOff hPolyLen hPolyLen64 hRateLen64 hRateOff
    hChk hLive hMem (fun _ => rfl) (Nat.le_refl 0) (fun h => by cases h) hHwsLen hSlot hPolyAt hRateAt ?_
  intro pF hpFL hpFS hpFO
  simp only [rejWritePend, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
    Nat.zero_add, rejCandsFrom_0_eq_parseRej12Chunk24] at hpFS ⊢
  exact hCont pF hpFL hpFS hpFO

/-- One-shot flat-stack `BufReaches` theorem from `checkRejLadder`. -/
theorem bufReaches_rejLadder_flat_of_check
    {fn : V4Fn} {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {base exitBid : BlockId}
    {initEnv exitEnv : List RVal} {fuel : Nat}
    (hLadder : checkRejLadder fn base exitBid initEnv exitEnv fuel = true)
    {passVals : List Val} {sampled : Nat} (hSamp : sampled < 256)
    {stkBase : BitVec 64} {slotOff rateOff stkLen : Nat}
    {stkBs : List (BitVec 8)} {stkIdx : Nat}
    (hSlotOff : slotOff + 544 ≤ stkLen) (hRateOff : rateOff + 24 ≤ stkLen)
    (hDisj : slotOff + 544 ≤ rateOff ∨ rateOff + 24 ≤ slotOff)
    (hStkLen : stkBs.length = stkLen) (hStkLen64 : stkLen ≤ 2 ^ 64)
    {rs : RegEnv} {hws : List (BitVec 16)} {m : BufMem}
    (hHwsLen : hws.length = 272) (hSlot : (stkBs.drop slotOff).take 544 = packHalfwordsLE hws)
    (hStkAt : m[stkIdx]? = some (.init stkBase .full stkBs))
    (hCont : ∀ stkBsFinal : List (BitVec 8),
      stkBsFinal.length = stkLen →
      (stkBsFinal.drop slotOff).take 544 =
        packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 ((stkBs.drop rateOff).take 24))) →
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → stkBsFinal[i]? = stkBs[i]?) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop exitBid
        (exitEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
          (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24)
          (parseRej12Chunk24 ((stkBs.drop rateOff).take 24)).length))
        rs (m.set stkIdx (.init stkBase .full stkBsFinal)) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop base
      (initEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
        (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24) 0))
      rs m arm64BufRawSem := by
  obtain ⟨hMem, hLive, hChk⟩ := rejLadder_extract hLadder
  refine bufReaches_rejNodes_flat_of_check hSamp hSlotOff hRateOff hDisj hStkLen hStkLen64
    hChk hLive hMem (fun _ => rfl) (Nat.le_refl 0) (fun h => by cases h) hHwsLen hSlot hStkAt ?_
  intro pF hpFL hpFS hpFO
  simp only [rejWritePend, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
    Nat.zero_add, rejCandsFrom_0_eq_parseRej12Chunk24] at hpFS ⊢
  exact hCont pF hpFL hpFS hpFO

/-- One-shot split-buffer `BufReaches` theorem from `checkRejLadderWith` (explicit `topoBids`). -/
theorem bufReaches_rejLadderWith_of_check
    {fn : V4Fn} {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {base exitBid : BlockId}
    {initEnv exitEnv : List RVal} {topoBids : List BlockId}
    (hLadder : checkRejLadderWith fn base exitBid initEnv exitEnv topoBids = true)
    {passVals : List Val} {sampled : Nat} (hSamp : sampled < 256)
    {polyBase rateBase : BitVec 64} {slotOff rateOff polyLen : Nat}
    {polyBs rateBs : List (BitVec 8)} {polyIdx rateIdx : Nat} (hNeIdx : polyIdx ≠ rateIdx)
    (hSlotOff : slotOff + 544 ≤ polyLen) (hPolyLen : polyBs.length = polyLen)
    (hPolyLen64 : polyLen ≤ 2 ^ 64)
    (hRateLen64 : rateBs.length ≤ 2 ^ 64) (hRateOff : rateOff + 24 ≤ rateBs.length)
    {rs : RegEnv} {hws : List (BitVec 16)} {m : BufMem}
    (hHwsLen : hws.length = 272) (hSlot : (polyBs.drop slotOff).take 544 = packHalfwordsLE hws)
    (hPolyAt : m[polyIdx]? = some (.init polyBase .full polyBs))
    (hRateAt : m[rateIdx]? = some (.init rateBase .full rateBs))
    (hCont : ∀ polyBsFinal : List (BitVec 8),
      polyBsFinal.length = polyLen →
      (polyBsFinal.drop slotOff).take 544 =
        packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 ((rateBs.drop rateOff).take 24))) →
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → polyBsFinal[i]? = polyBs[i]?) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop exitBid
        (exitEnv.map (RVal.denote passVals sampled (polyBase + BitVec.ofNat 64 slotOff)
          (rateBase + BitVec.ofNat 64 rateOff) ((rateBs.drop rateOff).take 24)
          (parseRej12Chunk24 ((rateBs.drop rateOff).take 24)).length))
        rs (m.set polyIdx (.init polyBase .full polyBsFinal)) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop base
      (initEnv.map (RVal.denote passVals sampled (polyBase + BitVec.ofNat 64 slotOff)
        (rateBase + BitVec.ofNat 64 rateOff) ((rateBs.drop rateOff).take 24) 0))
      rs m arm64BufRawSem := by
  obtain ⟨nodes, hMem, hLive, hChk⟩ := rejLadderWith_extract hLadder
  refine bufReaches_rejNodes_of_check hSamp hNeIdx hSlotOff hPolyLen hPolyLen64 hRateLen64 hRateOff
    hChk hLive hMem (fun _ => rfl) (Nat.le_refl 0) (fun h => by cases h) hHwsLen hSlot hPolyAt hRateAt ?_
  intro pF hpFL hpFS hpFO
  simp only [rejWritePend, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
    Nat.zero_add, rejCandsFrom_0_eq_parseRej12Chunk24] at hpFS ⊢
  exact hCont pF hpFL hpFS hpFO

/-- One-shot flat-stack `BufReaches` theorem from `checkRejLadderWith` (explicit `topoBids`). -/
theorem bufReaches_rejLadderWith_flat_of_check
    {fn : V4Fn} {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {base exitBid : BlockId}
    {initEnv exitEnv : List RVal} {topoBids : List BlockId}
    (hLadder : checkRejLadderWith fn base exitBid initEnv exitEnv topoBids = true)
    {passVals : List Val} {sampled : Nat} (hSamp : sampled < 256)
    {stkBase : BitVec 64} {slotOff rateOff stkLen : Nat}
    {stkBs : List (BitVec 8)} {stkIdx : Nat}
    (hSlotOff : slotOff + 544 ≤ stkLen) (hRateOff : rateOff + 24 ≤ stkLen)
    (hDisj : slotOff + 544 ≤ rateOff ∨ rateOff + 24 ≤ slotOff)
    (hStkLen : stkBs.length = stkLen) (hStkLen64 : stkLen ≤ 2 ^ 64)
    {rs : RegEnv} {hws : List (BitVec 16)} {m : BufMem}
    (hHwsLen : hws.length = 272) (hSlot : (stkBs.drop slotOff).take 544 = packHalfwordsLE hws)
    (hStkAt : m[stkIdx]? = some (.init stkBase .full stkBs))
    (hCont : ∀ stkBsFinal : List (BitVec 8),
      stkBsFinal.length = stkLen →
      (stkBsFinal.drop slotOff).take 544 =
        packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 ((stkBs.drop rateOff).take 24))) →
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → stkBsFinal[i]? = stkBs[i]?) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop exitBid
        (exitEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
          (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24)
          (parseRej12Chunk24 ((stkBs.drop rateOff).take 24)).length))
        rs (m.set stkIdx (.init stkBase .full stkBsFinal)) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop base
      (initEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
        (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24) 0))
      rs m arm64BufRawSem := by
  obtain ⟨nodes, hMem, hLive, hChk⟩ := rejLadderWith_extract hLadder
  refine bufReaches_rejNodes_flat_of_check hSamp hSlotOff hRateOff hDisj hStkLen hStkLen64
    hChk hLive hMem (fun _ => rfl) (Nat.le_refl 0) (fun h => by cases h) hHwsLen hSlot hStkAt ?_
  intro pF hpFL hpFS hpFO
  simp only [rejWritePend, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
    Nat.zero_add, rejCandsFrom_0_eq_parseRej12Chunk24] at hpFS ⊢
  exact hCont pF hpFL hpFS hpFO

/-! ### 2.2 Total (`wpBlockTerm`) & Partial/Divergence (`jump`, `wpBlockPartial`) Rejection Lifts -/

/-- Flat-stack `jump` (total, partial, or coinductive) soundness for `checkRejLadder`. -/
theorem jump_rejLadder_flat_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {jump : BlockId → List Val → SepProp}
    (hStep : ∀ b vs,
      wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit jump b vs ⊢ jump b vs)
    {base exitBid : BlockId} {initEnv exitEnv : List RVal} {fuel : Nat}
    (hLadder : checkRejLadder fn base exitBid initEnv exitEnv fuel = true)
    {passVals : List Val} {sampled : Nat} (hSamp : sampled < 256)
    {stkBase : BitVec 64} {slotOff rateOff stkLen : Nat}
    {stkBs : List (BitVec 8)} {hws : List (BitVec 16)} {F : SepProp}
    (hSlotOff : slotOff + 544 ≤ stkLen) (hRateOff : rateOff + 24 ≤ stkLen)
    (hDisj : slotOff + 544 ≤ rateOff ∨ rateOff + 24 ≤ slotOff)
    (hStkLen : stkBs.length = stkLen) (hStkLen64 : stkLen ≤ 2 ^ 64)
    (hHwsLen : hws.length = 272) (hSlot : (stkBs.drop slotOff).take 544 = packHalfwordsLE hws)
    (hCont : ∀ stkBsFinal : List (BitVec 8),
      stkBsFinal.length = stkLen →
      (stkBsFinal.drop slotOff).take 544 =
        packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 ((stkBs.drop rateOff).take 24))) →
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → stkBsFinal[i]? = stkBs[i]?) →
      (ptsTo stkBase .full stkBsFinal ∗ F) ⊢ jump exitBid
        (exitEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
          (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24)
          (parseRej12Chunk24 ((stkBs.drop rateOff).take 24)).length))) :
    (ptsTo stkBase .full stkBs ∗ F) ⊢ jump base
      (initEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
        (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24) 0)) := by
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ stkBsFinal : List (BitVec 8),
      stkBsFinal.length = stkLen ∧
      (stkBsFinal.drop slotOff).take 544 =
        packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 ((stkBs.drop rateOff).take 24))) ∧
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → stkBsFinal[i]? = stkBs[i]?) ∧
      out = .jump exitBid
        (exitEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
          (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24)
          (parseRej12Chunk24 ((stkBs.drop rateOff).take 24)).length)) [] ∧
      m' = [.init stkBase .full stkBsFinal]
  have hReach := bufReaches_rejLadder_flat_of_check (symAddr := envCtx.symAddr) (ab := ab)
    (tls := cfg.tlsBase) (Stop := Stop) hLadder hSamp hSlotOff hRateOff hDisj hStkLen hStkLen64
    hHwsLen hSlot (stkIdx := 0) (m := [.init stkBase .full stkBs]) rfl fun stkBsFinal hL hS hO =>
      BufReaches.done _ _ _ _ ⟨stkBsFinal, hL, hS, hO, rfl, rfl⟩
  have hEmp : ∀ bs : List (BitVec 8),
      (interpBufMem arm64V4Arch.logic [.init stkBase .full bs] ∗ F) = (ptsTo stkBase .full bs ∗ F) :=
    fun bs => by simp [interpBufMem, ProofLib.Core.V5.interpBufCell]
  have hLift := jump_of_bufReaches (F := F) hStep hReach
    (fun _ _ _ _ ⟨pF, hL, hS, hO, hOut, hM'⟩ => by cases hOut; subst hM'; rw [hEmp]; exact hCont pF hL hS hO)
    (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
  rwa [hEmp] at hLift

/-- Total-mode (`wpBlockTerm`) flat-stack rejection ladder theorem. -/
theorem wpBlockTerm_rejLadder_flat_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {base exitBid : BlockId} {initEnv exitEnv : List RVal} {fuel : Nat}
    (hLadder : checkRejLadder fn base exitBid initEnv exitEnv fuel = true)
    {passVals : List Val} {sampled : Nat} (hSamp : sampled < 256)
    {stkBase : BitVec 64} {slotOff rateOff stkLen : Nat}
    {stkBs : List (BitVec 8)} {hws : List (BitVec 16)} {F : SepProp}
    (hSlotOff : slotOff + 544 ≤ stkLen) (hRateOff : rateOff + 24 ≤ stkLen)
    (hDisj : slotOff + 544 ≤ rateOff ∨ rateOff + 24 ≤ slotOff)
    (hStkLen : stkBs.length = stkLen) (hStkLen64 : stkLen ≤ 2 ^ 64)
    (hHwsLen : hws.length = 272) (hSlot : (stkBs.drop slotOff).take 544 = packHalfwordsLE hws)
    (hCont : ∀ stkBsFinal : List (BitVec 8),
      stkBsFinal.length = stkLen →
      (stkBsFinal.drop slotOff).take 544 =
        packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 ((stkBs.drop rateOff).take 24))) →
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → stkBsFinal[i]? = stkBs[i]?) →
      (ptsTo stkBase .full stkBsFinal ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit exitBid
          (exitEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
            (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24)
            (parseRej12Chunk24 ((stkBs.drop rateOff).take 24)).length))) :
    (ptsTo stkBase .full stkBs ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit base
        (initEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
          (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24) 0)) :=
  jump_rejLadder_flat_of_check
    (fun b vs => wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b vs)
    hLadder hSamp hSlotOff hRateOff hDisj hStkLen hStkLen64 hHwsLen hSlot hCont

/-- Partial/divergence-mode (`wpBlockPartial`) flat-stack rejection ladder theorem. -/
theorem wpBlockPartial_rejLadder_flat_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {base exitBid : BlockId} {initEnv exitEnv : List RVal} {fuel : Nat}
    (hLadder : checkRejLadder fn base exitBid initEnv exitEnv fuel = true)
    {passVals : List Val} {sampled : Nat} (hSamp : sampled < 256)
    {stkBase : BitVec 64} {slotOff rateOff stkLen : Nat}
    {stkBs : List (BitVec 8)} {hws : List (BitVec 16)} {F : SepProp}
    (hSlotOff : slotOff + 544 ≤ stkLen) (hRateOff : rateOff + 24 ≤ stkLen)
    (hDisj : slotOff + 544 ≤ rateOff ∨ rateOff + 24 ≤ slotOff)
    (hStkLen : stkBs.length = stkLen) (hStkLen64 : stkLen ≤ 2 ^ 64)
    (hHwsLen : hws.length = 272) (hSlot : (stkBs.drop slotOff).take 544 = packHalfwordsLE hws)
    (hCont : ∀ stkBsFinal : List (BitVec 8),
      stkBsFinal.length = stkLen →
      (stkBsFinal.drop slotOff).take 544 =
        packHalfwordsLE (rejWriteCandidates hws sampled (parseRej12Chunk24 ((stkBs.drop rateOff).take 24))) →
      (∀ i, (i < slotOff ∨ slotOff + 544 ≤ i) → stkBsFinal[i]? = stkBs[i]?) →
      (ptsTo stkBase .full stkBsFinal ∗ F) ⊢
        wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit exitBid
          (exitEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
            (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24)
            (parseRej12Chunk24 ((stkBs.drop rateOff).take 24)).length))) :
    (ptsTo stkBase .full stkBs ∗ F) ⊢
      wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit base
        (initEnv.map (RVal.denote passVals sampled (stkBase + BitVec.ofNat 64 slotOff)
          (stkBase + BitVec.ofNat 64 rateOff) ((stkBs.drop rateOff).take 24) 0)) :=
  jump_rejLadder_flat_of_check
    (fun b vs => wpBlockPartial_fold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b vs)
    hLadder hSamp hSlotOff hRateOff hDisj hStkLen hStkLen64 hHwsLen hSlot hCont

/-! ### 2.3 Reusable Rejection Chunk-Loop, Column-Loop, & Divergence Refill Combinators -/

/-- Generic inductive chunk-loop combinator in `BufReaches` over `rem` consecutive 24-byte chunks. -/
theorem bufReaches_rejChunkLoop {S : Type}
    {pfn : ProofLib.Core.V5.PromotedFn}
    {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {raw : BufRawSem} {Stop : StepOutcome → BufMem → Prop}
    (bHdr : BlockId) (mkArgs : Nat → Nat → S → List Val)
    (Inv : Nat → Nat → Nat → List (BitVec 16) → S → BufMem → Prop)
    (rateBs : List (BitVec 8))
    (hZero : ∀ rateOff sampled hws st m,
      Inv 0 rateOff sampled hws st m →
      BufReaches pfn symAddr ab tls Stop bHdr (mkArgs 0 sampled st) [] m raw)
    (hDone : ∀ rem rateOff sampled hws st m,
      256 ≤ sampled → Inv (rem + 1) rateOff sampled hws st m →
      BufReaches pfn symAddr ab tls Stop bHdr (mkArgs (rem + 1) sampled st) [] m raw)
    (hStep : ∀ rem rateOff sampled hws st m,
      sampled < 256 → Inv (rem + 1) rateOff sampled hws st m →
      (∀ st' m',
        let cs := parseRej12Chunk24 ((rateBs.drop rateOff).take 24)
        Inv rem (rateOff + 24) (sampled + cs.length) (rejWriteCandidates hws sampled cs) st' m' →
        BufReaches pfn symAddr ab tls Stop bHdr (mkArgs rem (sampled + cs.length) st') [] m' raw) →
      BufReaches pfn symAddr ab tls Stop bHdr (mkArgs (rem + 1) sampled st) [] m raw) :
    ∀ rem rateOff sampled hws st m,
      Inv rem rateOff sampled hws st m →
      BufReaches pfn symAddr ab tls Stop bHdr (mkArgs rem sampled st) [] m raw := by
  intro rem
  induction rem with
  | zero => exact hZero
  | succ rem' ih =>
    intro rateOff sampled hws st m hInv
    by_cases hLt : sampled < 256
    · exact hStep rem' rateOff sampled hws st m hLt hInv fun st' m' hInv' => ih (rateOff + 24) _ _ st' m' hInv'
    · exact hDone rem' rateOff sampled hws st m (Nat.le_of_not_lt hLt) hInv

/-- Generic inductive outer column/pass loop combinator over `P` passes (`P = 3` or `P = 4`). -/
theorem jump_rejColsLoop {S : Type} (P : Nat)
    (jump : BlockId → List Val → SepProp)
    (bHdr : BlockId) (mkArgs : Nat → S → List Val) (Inv : Nat → S → SepProp)
    (hDone : ∀ st, Inv P st ⊢ jump bHdr (mkArgs P st))
    (hStep : ∀ col st, col < P →
      (∀ st', Inv (col + 1) st' ⊢ jump bHdr (mkArgs (col + 1) st')) →
      Inv col st ⊢ jump bHdr (mkArgs col st)) :
    ∀ col st, col ≤ P → Inv col st ⊢ jump bHdr (mkArgs col st) := by
  suffices h : ∀ d col st, col + d = P → Inv col st ⊢ jump bHdr (mkArgs col st) by
    intro col st hle; exact h (P - col) col st (by omega)
  intro d; induction d with
  | zero => intro col st heq; rw [show col = P by omega]; exact hDone st
  | succ d' ih => intro col st heq; exact hStep col st (by omega) fun st' => ih (col + 1) st' (by omega)

/-- Coinductive divergence combinator for `SampleNttDiv*` refill loops over `wpBlockPartial_loop`. -/
theorem wpBlockPartial_rejRefill_diverge
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    (bHdr : BlockId) (RefillInv : Nat → List Val → SepProp)
    (hRound : ∀ (jump : BlockId → List Val → SepProp),
      (∀ r vs, RefillInv r vs ⊢ jump bHdr vs) →
      (∀ b vs, wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b vs ⊢ jump b vs) →
      (∀ b vs, wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit jump b vs ⊢ jump b vs) →
      ∀ r vs, RefillInv r vs ⊢
        wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit jump bHdr vs)
    {r0 : Nat} {args : List Val} :
    RefillInv r0 args ⊢
      wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bHdr args := by
  let Inv : List Val → SepProp := fun vs => ∃ₛ r : Nat, RefillInv r vs
  refine Entails.trans (AtomSep.sepExists_intro (fun r => RefillInv r args) r0) ?_
  refine wpBlockPartial_loop arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bHdr Inv ?_ args
  intro jump hInv hPart hStep vs
  exact AtomSep.sepExists_elim fun r =>
    hRound jump (fun r' vs' => Entails.trans (AtomSep.sepExists_intro (fun k => RefillInv k vs') r') (hInv vs'))
      hPart hStep r vs

/-! ## 3. Unified Keccak-24 NEON Loop Verifier (Total + Partial/Divergence, Flat-Stack + Slots) -/

/-- Extended `Keccak-f[1600]` symbolic value wrapping `KeccakNeonPermute.KVal` with `.const32`. -/
inductive K24Val where
  | base (v : KVal)
  | const32 (v : BitVec 32)

@[expose] def K24Val.beq : K24Val → K24Val → Bool
  | .base a, .base b => a.beq b | .const32 a, .const32 b => Nat.beq a.toNat b.toNat | _, _ => false

instance : BEq K24Val := ⟨K24Val.beq⟩

instance : LawfulBEq K24Val where
  eq_of_beq {a b} h := by
    change K24Val.beq a b = true at h
    cases a <;> cases b <;> simp only [K24Val.beq, Bool.false_eq_true] at h
    · exact congrArg K24Val.base (eq_of_beq (show (_ == _) = true from h))
    · exact congrArg K24Val.const32 (BitVec.eq_of_toNat_eq (Nat.beq_eq.mp h))
  rfl {a} := by
    change K24Val.beq a a = true
    cases a with
    | base v => exact beq_self_eq_true v
    | const32 v => simp [K24Val.beq]

@[expose] def K24Val.denote (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (lanes scr : Nat → BitVec 128) (passVals : List Val) : K24Val → Val
  | .base v => v.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals
  | .const32 v => .int .w32 v

@[expose] def k24EnvGet : List K24Val → Nat → K24Val
  | [], _ => .base (.const64 0#64) | v :: _, 0 => v | _ :: rest, i + 1 => k24EnvGet rest i

@[expose] def simKeccak24Pure (op : CorePureOp) (args : List K24Val) : Option K24Val :=
  match op, args with
  | .const .w32 v, [] => some (.const32 v)
  | .zext .w32 .w64, [.const32 v] => some (.base (.const64 (v.zeroExtend 64)))
  | _, _ =>
    match args.mapM (fun | .base v => some v | .const32 _ => none) with
    | some vs => (simKeccakPure op vs).map .base | none => none

@[expose] def simKeccak24Raw (r : RawId) (args : List K24Val) : Option K24Val :=
  match args.mapM (fun | .base v => some v | .const32 _ => none) with
  | some vs => (simKeccakRaw r vs).map .base | none => none

@[expose] def simKeccak24Ops :
    List Op → List K24Val → List (BitVec 64 × KExpr) →
      Option (List K24Val × List (BitVec 64 × KExpr))
  | [], env, slots => some (env, slots)
  | op :: rest, env, slots =>
    match op with
    | .pure pOp argIdxs =>
      match simKeccak24Pure pOp (argIdxs.map (k24EnvGet env)) with
      | some v => simKeccak24Ops rest (v :: env) slots | none => none
    | .isaRaw r argIdxs =>
      match simKeccak24Raw r (argIdxs.map (k24EnvGet env)) with
      | some v => simKeccak24Ops rest (v :: env) slots | none => none
    | .load .w64 addrIdx =>
      match k24EnvGet env addrIdx with
      | .base .rcPtr => simKeccak24Ops rest (.base .rcVal64 :: env) slots | _ => none
    | .load .w128 addrIdx =>
      match k24EnvGet env addrIdx with
      | .base (.ab off) =>
        match slotPull off slots with
        | some (e, _) => simKeccak24Ops rest (.base (.v128 e) :: env) slots | none => none
      | _ => none
    | .store .w128 addrIdx valIdx =>
      match k24EnvGet env addrIdx, k24EnvGet env valIdx with
      | .base (.ab off), .base (.v128 eNew) =>
        match slotPull off slots with
        | some (_, rem) => simKeccak24Ops rest env ((off, eNew) :: rem) | none => none
      | _, _ => none
    | _ => none

/-- Unified Keccak-24 loop configuration supporting write-before-read (`inLane? ≠ outLane?`) slots. -/
structure KeccakLoopCfg where
  params : List KParamDesc
  slots : List (Nat × Option Nat × Option Nat)
  exitArgs : List KExitDesc

@[expose] def KeccakLoopCfg.inSlots (cfg : KeccakLoopCfg) : List (BitVec 64 × Option Nat) :=
  cfg.slots.map fun (o, inL, _) => (BitVec.ofNat 64 o, inL)

@[expose] def KeccakLoopCfg.outSlots (cfg : KeccakLoopCfg) : List (BitVec 64 × Option Nat) :=
  cfg.slots.map fun (o, _, outL) => (BitVec.ofNat 64 o, outL)

@[expose] def KeccakLoopCfg.ofInOut (params : List KParamDesc)
    (inSlots outSlots : List (Nat × Option Nat)) (exitArgs : List KExitDesc) : KeccakLoopCfg :=
  { params, slots := (inSlots.zip outSlots).map fun (a, b) => (a.1, a.2, b.2), exitArgs }

@[expose] def KeccakLoopCfg.ofSpills (params : List KParamDesc)
    (inSpills exitSpills : List (Nat × Nat)) (writtenOffs : List Nat)
    (exitArgs : List KExitDesc) : KeccakLoopCfg :=
  let allOffs := (writtenOffs ++ inSpills.map Prod.fst ++ exitSpills.map Prod.fst).eraseDups
  { params,
    slots := allOffs.map fun o =>
      (o, (inSpills.find? (fun p => p.1 == o)).map Prod.snd,
          (exitSpills.find? (fun p => p.1 == o)).map Prod.snd),
    exitArgs }

@[expose] def KeccakLoopCfg.ofKeccakLoopSpec (spec : KeccakLoopSpec) : KeccakLoopCfg :=
  { params := spec.params, slots := spec.slots.map fun (o, k) => (o.toNat, k, k), exitArgs := spec.exitArgs }

@[expose] def KeccakLoopCfg.valid (cfg : KeccakLoopCfg) : Bool :=
  cfg.params.all (fun | .lane k => Nat.blt k 25 | _ => true) &&
  cfg.exitArgs.all (fun | .lane k => Nat.blt k 25 | _ => true) &&
  cfg.slots.all (fun (_, inL, outL) =>
    (match inL with | none => true | some k => Nat.blt k 25 && (outL == some k)) &&
    (match outL with | none => true | some k => Nat.blt k 25))

@[expose] def natDisjointAll (o : Nat) : List Nat → Bool
  | [] => true
  | o' :: rest => (Nat.ble (Nat.add o 16) o' || Nat.ble (Nat.add o' 16) o) && natDisjointAll o rest

private theorem natDisjointAll_eq (o : Nat) (xs : List Nat) :
    natDisjointAll o xs = xs.all (fun o' => Nat.ble (o + 16) o' || Nat.ble (o' + 16) o) := by
  induction xs with
  | nil => rfl
  | cons o' rest ih =>
    dsimp only [natDisjointAll, List.all_cons]; rw [ih]

@[expose] def KeccakLoopCfg.slotsDisjointIn (stkLen : Nat) : List Nat → Bool
  | [] => true
  | o :: rest => Nat.ble (o + 16) stkLen && natDisjointAll o rest && KeccakLoopCfg.slotsDisjointIn stkLen rest

@[expose] def KeccakLoopCfg.flatValid (stkLen : Nat) (cfg : KeccakLoopCfg) : Bool :=
  cfg.valid && KeccakLoopCfg.slotsDisjointIn stkLen (cfg.slots.map Prod.fst)

@[expose] def simKeccak24Chain (fn : V4Fn) (hdrBid exitBid : BlockId) (cfg : KeccakLoopCfg) :
    Nat → BlockId → List K24Val → List (BitVec 64 × KExpr) → Bool
  | 0, _, _, _ => false
  | fuel + 1, bid, env, slots =>
    match fn.blocks[bid]? with
    | none => false
    | some blk =>
      match simKeccak24Ops blk.ops env slots with
      | none => false
      | some (env', slots') =>
        match blk.term with
        | .br tgt argIdxs =>
          simKeccak24Chain fn hdrBid exitBid cfg fuel tgt (argIdxs.map (k24EnvGet env')).reverse slots'
        | .condBr cIdx tBid tArgs fBid fArgs =>
          (tBid == hdrBid) && (fBid == exitBid) &&
          (k24EnvGet env' cIdx == .base (.cmpNeNext 0xc0#64)) &&
          (tArgs.map (k24EnvGet env') == cfg.params.map (fun p => .base p.nextKVal)) &&
          (fArgs.map (k24EnvGet env') == cfg.exitArgs.map (fun e => .base e.nextKVal)) &&
          checkFinalSlots cfg.outSlots slots'
        | _ => false

@[expose] def slotPullFast {α : Type} (off : BitVec 64) :
    List (BitVec 64 × α) → Option (α × List (BitVec 64 × α))
  | [] => none
  | p :: rest =>
    match Nat.beq p.1.toNat off.toNat with
    | true => some (p.2, rest)
    | false =>
      match slotPullFast off rest with
      | some (v', rem) => some (v', p :: rem)
      | none => none

@[expose] def kSpecC0 : KExpr := (.xor (.var 0) (.xor (.var 5) (.xor (.var 10) (.xor (.var 15) (.var 20)))))
@[expose] def kSpecC1 : KExpr := (.xor (.var 1) (.xor (.var 6) (.xor (.var 11) (.xor (.var 16) (.var 21)))))
@[expose] def kSpecC2 : KExpr := (.xor (.var 2) (.xor (.var 7) (.xor (.var 12) (.xor (.var 17) (.var 22)))))
@[expose] def kSpecC3 : KExpr := (.xor (.var 3) (.xor (.var 8) (.xor (.var 13) (.xor (.var 18) (.var 23)))))
@[expose] def kSpecC4 : KExpr := (.xor (.var 4) (.xor (.var 9) (.xor (.var 14) (.xor (.var 19) (.var 24)))))
@[expose] def kSpecB0 : KExpr := (.xor (.var 0) (.xor (.var 4) (.xor (.var 9) (.xor (.var 14) (.xor (.var 19) (.xor (.var 24) (.rot2d 1 kSpecC1)))))))
@[expose] def kSpecB1 : KExpr := (.rot2d 44 (.xor (.var 0) (.xor (.var 5) (.xor (.var 6) (.xor (.var 10) (.xor (.var 15) (.xor (.var 20) (.rot2d 1 kSpecC2))))))))
@[expose] def kSpecB2 : KExpr := (.rot2d 43 (.xor (.var 1) (.xor (.var 6) (.xor (.var 11) (.xor (.var 12) (.xor (.var 16) (.xor (.var 21) (.rot2d 1 kSpecC3))))))))
@[expose] def kSpecB3 : KExpr := (.rot2d 21 (.xor (.var 2) (.xor (.var 7) (.xor (.var 12) (.xor (.var 17) (.xor (.var 18) (.xor (.var 22) (.rot2d 1 kSpecC4))))))))
@[expose] def kSpecB4 : KExpr := (.rot2d 14 (.xor (.var 3) (.xor (.var 8) (.xor (.var 13) (.xor (.var 18) (.xor (.var 23) (.xor (.var 24) (.rot2d 1 kSpecC0))))))))
@[expose] def kSpecB5 : KExpr := (.rot2d 28 (.xor (.var 2) (.xor (.var 3) (.xor (.var 7) (.xor (.var 12) (.xor (.var 17) (.xor (.var 22) (.rot2d 1 kSpecC4))))))))
@[expose] def kSpecB6 : KExpr := (.rot2d 20 (.xor (.var 3) (.xor (.var 8) (.xor (.var 9) (.xor (.var 13) (.xor (.var 18) (.xor (.var 23) (.rot2d 1 kSpecC0))))))))
@[expose] def kSpecB7 : KExpr := (.rot2d 3 (.xor (.var 4) (.xor (.var 9) (.xor (.var 10) (.xor (.var 14) (.xor (.var 19) (.xor (.var 24) (.rot2d 1 kSpecC1))))))))
@[expose] def kSpecB8 : KExpr := (.rot2d 45 (.xor (.var 0) (.xor (.var 5) (.xor (.var 10) (.xor (.var 15) (.xor (.var 16) (.xor (.var 20) (.rot2d 1 kSpecC2))))))))
@[expose] def kSpecB9 : KExpr := (.rot2d 61 (.xor (.var 1) (.xor (.var 6) (.xor (.var 11) (.xor (.var 16) (.xor (.var 21) (.xor (.var 22) (.rot2d 1 kSpecC3))))))))
@[expose] def kSpecB10 : KExpr := (.rot2d 1 (.xor (.var 0) (.xor (.var 1) (.xor (.var 5) (.xor (.var 10) (.xor (.var 15) (.xor (.var 20) (.rot2d 1 kSpecC2))))))))
@[expose] def kSpecB11 : KExpr := (.rot2d 6 (.xor (.var 1) (.xor (.var 6) (.xor (.var 7) (.xor (.var 11) (.xor (.var 16) (.xor (.var 21) (.rot2d 1 kSpecC3))))))))
@[expose] def kSpecB12 : KExpr := (.rot2d 25 (.xor (.var 2) (.xor (.var 7) (.xor (.var 12) (.xor (.var 13) (.xor (.var 17) (.xor (.var 22) (.rot2d 1 kSpecC4))))))))
@[expose] def kSpecB13 : KExpr := (.rot2d 8 (.xor (.var 3) (.xor (.var 8) (.xor (.var 13) (.xor (.var 18) (.xor (.var 19) (.xor (.var 23) (.rot2d 1 kSpecC0))))))))
@[expose] def kSpecB14 : KExpr := (.rot2d 18 (.xor (.var 4) (.xor (.var 9) (.xor (.var 14) (.xor (.var 19) (.xor (.var 20) (.xor (.var 24) (.rot2d 1 kSpecC1))))))))
@[expose] def kSpecB15 : KExpr := (.rot2d 27 (.xor (.var 3) (.xor (.var 4) (.xor (.var 8) (.xor (.var 13) (.xor (.var 18) (.xor (.var 23) (.rot2d 1 kSpecC0))))))))
@[expose] def kSpecB16 : KExpr := (.rot2d 36 (.xor (.var 4) (.xor (.var 5) (.xor (.var 9) (.xor (.var 14) (.xor (.var 19) (.xor (.var 24) (.rot2d 1 kSpecC1))))))))
@[expose] def kSpecB17 : KExpr := (.rot2d 10 (.xor (.var 0) (.xor (.var 5) (.xor (.var 10) (.xor (.var 11) (.xor (.var 15) (.xor (.var 20) (.rot2d 1 kSpecC2))))))))
@[expose] def kSpecB18 : KExpr := (.rot2d 15 (.xor (.var 1) (.xor (.var 6) (.xor (.var 11) (.xor (.var 16) (.xor (.var 17) (.xor (.var 21) (.rot2d 1 kSpecC3))))))))
@[expose] def kSpecB19 : KExpr := (.rot2d 56 (.xor (.var 2) (.xor (.var 7) (.xor (.var 12) (.xor (.var 17) (.xor (.var 22) (.xor (.var 23) (.rot2d 1 kSpecC4))))))))
@[expose] def kSpecB20 : KExpr := (.rot2d 62 (.xor (.var 1) (.xor (.var 2) (.xor (.var 6) (.xor (.var 11) (.xor (.var 16) (.xor (.var 21) (.rot2d 1 kSpecC3))))))))
@[expose] def kSpecB21 : KExpr := (.rot2d 55 (.xor (.var 2) (.xor (.var 7) (.xor (.var 8) (.xor (.var 12) (.xor (.var 17) (.xor (.var 22) (.rot2d 1 kSpecC4))))))))
@[expose] def kSpecB22 : KExpr := (.rot2d 39 (.xor (.var 3) (.xor (.var 8) (.xor (.var 13) (.xor (.var 14) (.xor (.var 18) (.xor (.var 23) (.rot2d 1 kSpecC0))))))))
@[expose] def kSpecB23 : KExpr := (.rot2d 41 (.xor (.var 4) (.xor (.var 9) (.xor (.var 14) (.xor (.var 15) (.xor (.var 19) (.xor (.var 24) (.rot2d 1 kSpecC1))))))))
@[expose] def kSpecB24 : KExpr := (.rot2d 2 (.xor (.var 0) (.xor (.var 5) (.xor (.var 10) (.xor (.var 15) (.xor (.var 20) (.xor (.var 21) (.rot2d 1 kSpecC2))))))))

@[expose] def kSpecRoundList : List KExpr :=
  [ (.xor (.var 0) (.xor (.var 4) (.xor (.var 9) (.xor (.var 14) (.xor (.var 19) (.xor (.var 24) (.xor .rc (.xor (.bic kSpecB2 kSpecB1) (.rot2d 1 kSpecC1)))))))))
  , (.xor (.bic kSpecB3 kSpecB2) kSpecB1), (.xor (.bic kSpecB4 kSpecB3) kSpecB2), (.xor (.bic kSpecB0 kSpecB4) kSpecB3), (.xor (.bic kSpecB1 kSpecB0) kSpecB4)
  , (.xor (.bic kSpecB7 kSpecB6) kSpecB5), (.xor (.bic kSpecB8 kSpecB7) kSpecB6), (.xor (.bic kSpecB9 kSpecB8) kSpecB7), (.xor (.bic kSpecB5 kSpecB9) kSpecB8), (.xor (.bic kSpecB6 kSpecB5) kSpecB9)
  , (.xor (.bic kSpecB12 kSpecB11) kSpecB10), (.xor (.bic kSpecB13 kSpecB12) kSpecB11), (.xor (.bic kSpecB14 kSpecB13) kSpecB12), (.xor (.bic kSpecB10 kSpecB14) kSpecB13), (.xor (.bic kSpecB11 kSpecB10) kSpecB14)
  , (.xor (.bic kSpecB17 kSpecB16) kSpecB15), (.xor (.bic kSpecB18 kSpecB17) kSpecB16), (.xor (.bic kSpecB19 kSpecB18) kSpecB17), (.xor (.bic kSpecB15 kSpecB19) kSpecB18), (.xor (.bic kSpecB16 kSpecB15) kSpecB19)
  , (.xor (.bic kSpecB22 kSpecB21) kSpecB20), (.xor (.bic kSpecB23 kSpecB22) kSpecB21), (.xor (.bic kSpecB24 kSpecB23) kSpecB22), (.xor (.bic kSpecB20 kSpecB24) kSpecB23), (.xor (.bic kSpecB21 kSpecB20) kSpecB24) ]

@[expose] def kSpecRoundTree : ProofLib.Arm64.V4.IdxTree KExpr := idxTreeOfList kSpecRoundList

@[expose] def keccakSpecRoundFast (k : Nat) : KExpr :=
  match k with
  | 0 => (.xor (.var 0) (.xor (.var 4) (.xor (.var 9) (.xor (.var 14) (.xor (.var 19) (.xor (.var 24) (.xor .rc (.xor (.bic kSpecB2 kSpecB1) (.rot2d 1 kSpecC1)))))))))
  | 1 => (.xor (.bic kSpecB3 kSpecB2) kSpecB1)
  | 2 => (.xor (.bic kSpecB4 kSpecB3) kSpecB2)
  | 3 => (.xor (.bic kSpecB0 kSpecB4) kSpecB3)
  | 4 => (.xor (.bic kSpecB1 kSpecB0) kSpecB4)
  | 5 => (.xor (.bic kSpecB7 kSpecB6) kSpecB5)
  | 6 => (.xor (.bic kSpecB8 kSpecB7) kSpecB6)
  | 7 => (.xor (.bic kSpecB9 kSpecB8) kSpecB7)
  | 8 => (.xor (.bic kSpecB5 kSpecB9) kSpecB8)
  | 9 => (.xor (.bic kSpecB6 kSpecB5) kSpecB9)
  | 10 => (.xor (.bic kSpecB12 kSpecB11) kSpecB10)
  | 11 => (.xor (.bic kSpecB13 kSpecB12) kSpecB11)
  | 12 => (.xor (.bic kSpecB14 kSpecB13) kSpecB12)
  | 13 => (.xor (.bic kSpecB10 kSpecB14) kSpecB13)
  | 14 => (.xor (.bic kSpecB11 kSpecB10) kSpecB14)
  | 15 => (.xor (.bic kSpecB17 kSpecB16) kSpecB15)
  | 16 => (.xor (.bic kSpecB18 kSpecB17) kSpecB16)
  | 17 => (.xor (.bic kSpecB19 kSpecB18) kSpecB17)
  | 18 => (.xor (.bic kSpecB15 kSpecB19) kSpecB18)
  | 19 => (.xor (.bic kSpecB16 kSpecB15) kSpecB19)
  | 20 => (.xor (.bic kSpecB22 kSpecB21) kSpecB20)
  | 21 => (.xor (.bic kSpecB23 kSpecB22) kSpecB21)
  | 22 => (.xor (.bic kSpecB24 kSpecB23) kSpecB22)
  | 23 => (.xor (.bic kSpecB20 kSpecB24) kSpecB23)
  | 24 => (.xor (.bic kSpecB21 kSpecB20) kSpecB24)
  | n => keccakSpecRound n

private theorem keccakSpecRoundFast_eq (k : Nat) : keccakSpecRoundFast k = keccakSpecRound k := by
  have hC0 : KeccakNeonPermute.keccakCExpr 0 = kSpecC0 := rfl
  have hC1 : KeccakNeonPermute.keccakCExpr 1 = kSpecC1 := rfl
  have hC2 : KeccakNeonPermute.keccakCExpr 2 = kSpecC2 := rfl
  have hC3 : KeccakNeonPermute.keccakCExpr 3 = kSpecC3 := rfl
  have hC4 : KeccakNeonPermute.keccakCExpr 4 = kSpecC4 := rfl
  have hB0 : KeccakNeonPermute.keccakBRhoPiExpr 0 = kSpecB0 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC4, hC1]; rfl
  have hB1 : KeccakNeonPermute.keccakBRhoPiExpr 1 = kSpecB1 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC0, hC2]; rfl
  have hB2 : KeccakNeonPermute.keccakBRhoPiExpr 2 = kSpecB2 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC1, hC3]; rfl
  have hB3 : KeccakNeonPermute.keccakBRhoPiExpr 3 = kSpecB3 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC2, hC4]; rfl
  have hB4 : KeccakNeonPermute.keccakBRhoPiExpr 4 = kSpecB4 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC3, hC0]; rfl
  have hB5 : KeccakNeonPermute.keccakBRhoPiExpr 5 = kSpecB5 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC2, hC4]; rfl
  have hB6 : KeccakNeonPermute.keccakBRhoPiExpr 6 = kSpecB6 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC3, hC0]; rfl
  have hB7 : KeccakNeonPermute.keccakBRhoPiExpr 7 = kSpecB7 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC4, hC1]; rfl
  have hB8 : KeccakNeonPermute.keccakBRhoPiExpr 8 = kSpecB8 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC0, hC2]; rfl
  have hB9 : KeccakNeonPermute.keccakBRhoPiExpr 9 = kSpecB9 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC1, hC3]; rfl
  have hB10 : KeccakNeonPermute.keccakBRhoPiExpr 10 = kSpecB10 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC0, hC2]; rfl
  have hB11 : KeccakNeonPermute.keccakBRhoPiExpr 11 = kSpecB11 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC1, hC3]; rfl
  have hB12 : KeccakNeonPermute.keccakBRhoPiExpr 12 = kSpecB12 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC2, hC4]; rfl
  have hB13 : KeccakNeonPermute.keccakBRhoPiExpr 13 = kSpecB13 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC3, hC0]; rfl
  have hB14 : KeccakNeonPermute.keccakBRhoPiExpr 14 = kSpecB14 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC4, hC1]; rfl
  have hB15 : KeccakNeonPermute.keccakBRhoPiExpr 15 = kSpecB15 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC3, hC0]; rfl
  have hB16 : KeccakNeonPermute.keccakBRhoPiExpr 16 = kSpecB16 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC4, hC1]; rfl
  have hB17 : KeccakNeonPermute.keccakBRhoPiExpr 17 = kSpecB17 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC0, hC2]; rfl
  have hB18 : KeccakNeonPermute.keccakBRhoPiExpr 18 = kSpecB18 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC1, hC3]; rfl
  have hB19 : KeccakNeonPermute.keccakBRhoPiExpr 19 = kSpecB19 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC2, hC4]; rfl
  have hB20 : KeccakNeonPermute.keccakBRhoPiExpr 20 = kSpecB20 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC1, hC3]; rfl
  have hB21 : KeccakNeonPermute.keccakBRhoPiExpr 21 = kSpecB21 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC2, hC4]; rfl
  have hB22 : KeccakNeonPermute.keccakBRhoPiExpr 22 = kSpecB22 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC3, hC0]; rfl
  have hB23 : KeccakNeonPermute.keccakBRhoPiExpr 23 = kSpecB23 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC4, hC1]; rfl
  have hB24 : KeccakNeonPermute.keccakBRhoPiExpr 24 = kSpecB24 := by
    dsimp only [KeccakNeonPermute.keccakBRhoPiExpr, KeccakNeonPermute.keccakAThetaExpr, KeccakNeonPermute.keccakDExpr]
    rw [hC0, hC2]; rfl
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB0, hB2, hB1]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB1, hB3, hB2]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB2, hB4, hB3]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB3, hB0, hB4]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB4, hB1, hB0]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB5, hB7, hB6]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB6, hB8, hB7]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB7, hB9, hB8]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB8, hB5, hB9]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB9, hB6, hB5]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB10, hB12, hB11]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB11, hB13, hB12]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB12, hB14, hB13]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB13, hB10, hB14]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB14, hB11, hB10]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB15, hB17, hB16]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB16, hB18, hB17]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB17, hB19, hB18]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB18, hB15, hB19]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB19, hB16, hB15]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB20, hB22, hB21]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB21, hB23, hB22]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB22, hB24, hB23]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB23, hB20, hB24]; rfl
  · dsimp only [keccakSpecRoundFast, keccakSpecRound]; rw [hB24, hB21, hB20]; rfl
  · rfl

@[expose] def natCmpFast (a b : Nat) : Ordering :=
  match Nat.blt a b with
  | true => .lt
  | false => match Nat.beq a b with | true => .eq | false => .gt

private theorem natCmpFast_eq (a b : Nat) : natCmpFast a b = KeccakNeonPermute.natCmp a b := by
  dsimp only [natCmpFast, KeccakNeonPermute.natCmp]
  cases Nat.blt a b <;> cases Nat.beq a b <;> rfl

@[expose] def kExprBeqVar (k1 : Nat) : KExpr → Bool | .var k2 => Nat.beq k1 k2 | _ => false
@[expose] def kExprBeqRc : KExpr → Bool | .rc => true | _ => false
@[expose] def kExprBeqScratch (k1 : Nat) : KExpr → Bool | .scratch k2 => Nat.beq k1 k2 | _ => false

@[expose] def kExprBeqFast : KExpr → KExpr → Bool
  | .var k1, b => kExprBeqVar k1 b
  | .rc, b => kExprBeqRc b
  | .scratch k1, b => kExprBeqScratch k1 b
  | .xor a1 b1, b => match b with | .xor a2 b2 => kExprBeqFast a1 a2 && kExprBeqFast b1 b2 | _ => false
  | .bic a1 b1, b => match b with | .bic a2 b2 => kExprBeqFast a1 a2 && kExprBeqFast b1 b2 | _ => false
  | .or a1 b1, b => match b with | .or a2 b2 => kExprBeqFast a1 a2 && kExprBeqFast b1 b2 | _ => false
  | .add2d a1 b1, b => match b with | .add2d a2 b2 => kExprBeqFast a1 a2 && kExprBeqFast b1 b2 | _ => false
  | .shl2d s1 a1, b => match b with | .shl2d s2 a2 => Nat.beq s1 s2 && kExprBeqFast a1 a2 | _ => false
  | .usra2d s1 d1 n1, b => match b with | .usra2d s2 d2 n2 => Nat.beq s1 s2 && kExprBeqFast d1 d2 && kExprBeqFast n1 n2 | _ => false
  | .rot2d s1 a1, b => match b with | .rot2d s2 a2 => Nat.beq s1 s2 && kExprBeqFast a1 a2 | _ => false

private theorem kExprBeqFast_eq (a b : KExpr) : kExprBeqFast a b = a.beq b := by
  induction a generalizing b with
  | var k1 => cases b <;> rfl
  | rc => cases b <;> rfl
  | scratch k1 => cases b <;> rfl
  | xor a1 b1 iha ihb => cases b <;> simp only [kExprBeqFast, KExpr.beq, iha, ihb]
  | bic a1 b1 iha ihb => cases b <;> simp only [kExprBeqFast, KExpr.beq, iha, ihb]
  | or a1 b1 iha ihb => cases b <;> simp only [kExprBeqFast, KExpr.beq, iha, ihb]
  | add2d a1 b1 iha ihb => cases b <;> simp only [kExprBeqFast, KExpr.beq, iha, ihb]
  | shl2d s1 a1 iha => cases b <;> simp only [kExprBeqFast, KExpr.beq, iha]
  | usra2d s1 d1 n1 ihd ihn => cases b <;> simp only [kExprBeqFast, KExpr.beq, ihd, ihn]
  | rot2d s1 a1 iha => cases b <;> simp only [kExprBeqFast, KExpr.beq, iha]

@[expose] def kExprCmpVar (k1 : Nat) : KExpr → Ordering | .var k2 => natCmpFast k1 k2 | _ => .lt
@[expose] def kExprCmpRc : KExpr → Ordering | .var _ => .gt | .rc => .eq | _ => .lt
@[expose] def kExprCmpScratch (k1 : Nat) : KExpr → Ordering | .var _ | .rc => .gt | .scratch k2 => natCmpFast k1 k2 | _ => .lt

@[expose] def kExprCmpFast : KExpr → KExpr → Ordering
  | .var k1, b => kExprCmpVar k1 b
  | .rc, b => kExprCmpRc b
  | .scratch k1, b => kExprCmpScratch k1 b
  | .xor a1 b1, b =>
    match b with
    | .var _ | .rc | .scratch _ => .gt
    | .xor a2 b2 => match kExprCmpFast a1 a2 with | .eq => kExprCmpFast b1 b2 | o => o
    | _ => .lt
  | .bic a1 b1, b =>
    match b with
    | .var _ | .rc | .scratch _ | .xor _ _ => .gt
    | .bic a2 b2 => match kExprCmpFast a1 a2 with | .eq => kExprCmpFast b1 b2 | o => o
    | _ => .lt
  | .or a1 b1, b =>
    match b with
    | .var _ | .rc | .scratch _ | .xor _ _ | .bic _ _ => .gt
    | .or a2 b2 => match kExprCmpFast a1 a2 with | .eq => kExprCmpFast b1 b2 | o => o
    | _ => .lt
  | .add2d a1 b1, b =>
    match b with
    | .var _ | .rc | .scratch _ | .xor _ _ | .bic _ _ | .or _ _ => .gt
    | .add2d a2 b2 => match kExprCmpFast a1 a2 with | .eq => kExprCmpFast b1 b2 | o => o
    | _ => .lt
  | .shl2d s1 a1, b =>
    match b with
    | .var _ | .rc | .scratch _ | .xor _ _ | .bic _ _ | .or _ _ | .add2d _ _ => .gt
    | .shl2d s2 a2 => match natCmpFast s1 s2 with | .eq => kExprCmpFast a1 a2 | o => o
    | _ => .lt
  | .usra2d s1 d1 n1, b =>
    match b with
    | .usra2d s2 d2 n2 => match natCmpFast s1 s2 with | .eq => (match kExprCmpFast d1 d2 with | .eq => kExprCmpFast n1 n2 | o => o) | o => o
    | .rot2d _ _ => .lt
    | _ => .gt
  | .rot2d s1 a1, b =>
    match b with
    | .rot2d s2 a2 => match natCmpFast s1 s2 with | .eq => kExprCmpFast a1 a2 | o => o
    | _ => .gt

private theorem kExprCmpFast_eq (a b : KExpr) : kExprCmpFast a b = a.cmp b := by
  induction a generalizing b with
  | var k1 => cases b <;> first | exact natCmpFast_eq _ _ | rfl
  | rc => cases b <;> rfl
  | scratch k1 => cases b <;> first | exact natCmpFast_eq _ _ | rfl
  | xor a1 b1 iha ihb => cases b <;> first | rfl | (dsimp only [kExprCmpFast, KExpr.cmp]; rw [iha, ihb]; rfl)
  | bic a1 b1 iha ihb => cases b <;> first | rfl | (dsimp only [kExprCmpFast, KExpr.cmp]; rw [iha, ihb]; rfl)
  | or a1 b1 iha ihb => cases b <;> first | rfl | (dsimp only [kExprCmpFast, KExpr.cmp]; rw [iha, ihb]; rfl)
  | add2d a1 b1 iha ihb => cases b <;> first | rfl | (dsimp only [kExprCmpFast, KExpr.cmp]; rw [iha, ihb]; rfl)
  | shl2d s1 a1 iha => cases b <;> first | rfl | (dsimp only [kExprCmpFast, KExpr.cmp]; rw [natCmpFast_eq, iha]; rfl)
  | usra2d s1 d1 n1 ihd ihn => cases b <;> first | rfl | (dsimp only [kExprCmpFast, KExpr.cmp]; rw [natCmpFast_eq, ihd, ihn]; rfl)
  | rot2d s1 a1 iha => cases b <;> first | rfl | (dsimp only [kExprCmpFast, KExpr.cmp]; rw [natCmpFast_eq, iha]; rfl)

@[expose] def flattenXorAccFast : KExpr → List KExpr → List KExpr
  | .xor a b, acc => flattenXorAccFast a (flattenXorAccFast b acc)
  | e, acc => e :: acc

private theorem flattenXorAccFast_eq (e : KExpr) (acc : List KExpr) :
    flattenXorAccFast e acc = KeccakNeonPermute.flattenXorAcc e acc := by
  induction e generalizing acc with
  | xor a b iha ihb => dsimp only [flattenXorAccFast, KeccakNeonPermute.flattenXorAcc]; rw [ihb, iha]
  | _ => rfl

@[expose] def mergeSortedStepFast (x : KExpr) (xs : List KExpr) (recMerge : List KExpr → List KExpr) :
    List KExpr → List KExpr
  | [] => x :: xs
  | y :: ys =>
    match kExprCmpFast x y with
    | .gt => y :: mergeSortedStepFast x xs recMerge ys
    | _ => x :: recMerge (y :: ys)

@[expose] def mergeSortedFast : List KExpr → List KExpr → List KExpr
  | [], ys => ys
  | x :: xs, ys => mergeSortedStepFast x xs (mergeSortedFast xs) ys

private theorem mergeSortedStepFast_eq (x : KExpr) (xs : List KExpr)
    (f g : List KExpr → List KExpr) (hfg : ∀ l, f l = g l) :
    ∀ ys : List KExpr, mergeSortedStepFast x xs f ys = KeccakNeonPermute.mergeSortedStep x xs g ys
  | [] => rfl
  | y :: ys => by
    dsimp only [mergeSortedStepFast, KeccakNeonPermute.mergeSortedStep]
    rw [kExprCmpFast_eq]
    cases x.cmp y with
    | gt => exact congrArg (y :: ·) (mergeSortedStepFast_eq x xs f g hfg ys)
    | lt | eq => exact congrArg (x :: ·) (hfg (y :: ys))

private theorem mergeSortedFast_eq (xs ys : List KExpr) :
    mergeSortedFast xs ys = KeccakNeonPermute.mergeSorted xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs' ih =>
    dsimp only [mergeSortedFast, KeccakNeonPermute.mergeSorted]
    exact mergeSortedStepFast_eq x xs' _ _ ih ys

@[expose] def mkXorNode (x : KExpr) : KExpr → KExpr
  | .var k => .xor x (.var k)
  | .rc => .xor x .rc
  | .scratch k => .xor x (.scratch k)
  | .xor a b => .xor x (.xor a b)
  | .bic a b => .xor x (.bic a b)
  | .or a b => .xor x (.or a b)
  | .add2d a b => .xor x (.add2d a b)
  | .shl2d s a => .xor x (.shl2d s a)
  | .usra2d s d n => .xor x (.usra2d s d n)
  | .rot2d s a => .xor x (.rot2d s a)

private theorem mkXorNode_eq (x y : KExpr) : mkXorNode x y = .xor x y := by cases y <;> rfl

@[expose] def rebuildXorD : List KExpr → KExpr
  | [] => .var 0
  | [x] => x
  | x :: y :: rest => mkXorNode x (rebuildXorD (y :: rest))

private theorem rebuildXorD_eq (xs : List KExpr) : rebuildXorD xs = rebuildXor xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y tl => dsimp only [rebuildXorD, rebuildXor]; rw [mkXorNode_eq, ih]

@[expose] def wrapXorRes : KExpr → Option K24Val
  | .var k => some (.base (.v128 (.var k)))
  | .rc => some (.base (.v128 .rc))
  | .scratch k => some (.base (.v128 (.scratch k)))
  | .xor x y => some (.base (.v128 (.xor x y)))
  | .bic x y => some (.base (.v128 (.bic x y)))
  | .or x y => some (.base (.v128 (.or x y)))
  | .add2d x y => some (.base (.v128 (.add2d x y)))
  | .shl2d s x => some (.base (.v128 (.shl2d s x)))
  | .usra2d s d n => some (.base (.v128 (.usra2d s d n)))
  | .rot2d s x => some (.base (.v128 (.rot2d s x)))

private theorem wrapXorRes_eq (e : KExpr) : wrapXorRes e = some (.base (.v128 e)) := by
  cases e <;> rfl

@[expose] def mkXorSome (a b : KExpr) : Option K24Val :=
  match a with
  | .xor a1 a2 =>
    match b with
    | .xor b1 b2 =>
      wrapXorRes (rebuildXorD (mergeSortedFast (flattenXorAccFast a1 (flattenXorAccFast a2 [])) (flattenXorAccFast b1 (flattenXorAccFast b2 []))))
    | _ =>
      wrapXorRes (rebuildXorD (mergeSortedFast (flattenXorAccFast a1 (flattenXorAccFast a2 [])) [b]))
  | _ =>
    match b with
    | .xor b1 b2 =>
      wrapXorRes (rebuildXorD (mergeSortedFast [a] (flattenXorAccFast b1 (flattenXorAccFast b2 []))))
    | _ =>
      match kExprCmpFast a b with
      | .gt => some (.base (.v128 (.xor b a)))
      | _ => some (.base (.v128 (.xor a b)))

private theorem mkXorSome_eq (a b : KExpr) : mkXorSome a b = some (.base (.v128 (mkXor a b))) := by
  cases a with
  | xor a1 a2 =>
    cases b with
    | xor b1 b2 =>
      dsimp only [mkXorSome, mkXor]
      rw [wrapXorRes_eq, rebuildXorD_eq, mergeSortedFast_eq, flattenXorAccFast_eq, flattenXorAccFast_eq,
        flattenXorAccFast_eq, flattenXorAccFast_eq]; rfl
    | _ =>
      dsimp only [mkXorSome, mkXor]
      rw [wrapXorRes_eq, rebuildXorD_eq, mergeSortedFast_eq, flattenXorAccFast_eq, flattenXorAccFast_eq]; rfl
  | _ =>
    cases b with
    | xor b1 b2 =>
      dsimp only [mkXorSome, mkXor]
      rw [wrapXorRes_eq, rebuildXorD_eq, mergeSortedFast_eq, flattenXorAccFast_eq, flattenXorAccFast_eq]; rfl
    | _ =>
      dsimp only [mkXorSome, mkXor, KeccakNeonPermute.flattenXorAcc, KeccakNeonPermute.mergeSorted,
        KeccakNeonPermute.mergeSortedStep]
      rw [kExprCmpFast_eq]
      cases KExpr.cmp _ _ <;> rfl

@[expose] def mkOrSome (a b : KExpr) : Option K24Val :=
  match kExprBeqFast a b with | true => some (.base (.v128 a)) | false => some (.base (.v128 (.or a b)))

private theorem mkOrSome_eq (a b : KExpr) : mkOrSome a b = some (.base (.v128 (mkOr a b))) := by
  dsimp only [mkOrSome, mkOr]; rw [kExprBeqFast_eq]; cases a.beq b <;> rfl

@[expose] def mkUsraSome (sh : Nat) (vd vn : KExpr) : Option K24Val :=
  match vd with
  | .add2d x y =>
    match Nat.beq sh 63 with
    | true =>
      match kExprBeqFast x vn with
      | true => match kExprBeqFast y vn with | true => some (.base (.v128 (.rot2d 1 vn))) | false => some (.base (.v128 (.usra2d sh vd vn)))
      | false => some (.base (.v128 (.usra2d sh vd vn)))
    | false => some (.base (.v128 (.usra2d sh vd vn)))
  | .shl2d k x =>
    match Nat.beq (Nat.add k sh) 64 with
    | true =>
      match Nat.blt 0 k with
      | true =>
        match Nat.blt k 64 with
        | true => match kExprBeqFast x vn with | true => some (.base (.v128 (.rot2d k vn))) | false => some (.base (.v128 (.usra2d sh vd vn)))
        | false => some (.base (.v128 (.usra2d sh vd vn)))
      | false => some (.base (.v128 (.usra2d sh vd vn)))
    | false => some (.base (.v128 (.usra2d sh vd vn)))
  | _ => some (.base (.v128 (.usra2d sh vd vn)))

private theorem mkUsraSome_eq (sh : Nat) (vd vn : KExpr) :
    mkUsraSome sh vd vn = some (.base (.v128 (mkUsra sh vd vn))) := by
  cases vd with
  | add2d x y =>
    dsimp only [mkUsraSome, mkUsra]; rw [kExprBeqFast_eq, kExprBeqFast_eq]
    cases Nat.beq sh 63 <;> cases x.beq vn <;> cases y.beq vn <;> rfl
  | shl2d k x =>
    dsimp only [mkUsraSome, mkUsra]; rw [kExprBeqFast_eq]
    cases x.beq vn <;> cases Nat.blt 0 k <;> cases Nat.blt k 64 <;> cases Nat.beq (Nat.add k sh) 64 <;> rfl
  | _ => rfl

@[expose] def kValBeqV128 (a : KExpr) : KVal → Bool | .v128 b => kExprBeqFast a b | _ => false
@[expose] def kValBeqPass (i : Nat) : KVal → Bool | .pass j => Nat.beq i j | _ => false

@[expose] def kValBeqFast : KVal → KVal → Bool
  | .v128 a, b => kValBeqV128 a b
  | .pass i, b => kValBeqPass i b
  | .ab a, .ab b => Nat.beq a.toNat b.toNat
  | .const64 a, .const64 b => Nat.beq a.toNat b.toNat
  | .rcBase, .rcBase => true
  | .rcOff, .rcOff => true
  | .rcPtr, .rcPtr => true
  | .rcVal64, .rcVal64 => true
  | .rcOffNext, .rcOffNext => true
  | .subNext a, .subNext b => Nat.beq a.toNat b.toNat
  | .cmpEqNext a, .cmpEqNext b => Nat.beq a.toNat b.toNat
  | .cmpNeNext a, .cmpNeNext b => Nat.beq a.toNat b.toNat
  | .cmpUgeNext a, .cmpUgeNext b => Nat.beq a.toNat b.toNat
  | .cmpSltSub a, .cmpSltSub b => Nat.beq a.toNat b.toNat
  | .ovfSubNext a, .ovfSubNext b => Nat.beq a.toNat b.toNat
  | _, _ => false

private theorem kValBeqFast_eq (a b : KVal) : kValBeqFast a b = a.beq b := by
  cases a <;> cases b <;> first | rfl | exact kExprBeqFast_eq _ _

@[expose] def k24ValBeqFast : K24Val → K24Val → Bool
  | .base a, .base b => kValBeqFast a b
  | .const32 a, .const32 b => Nat.beq a.toNat b.toNat
  | _, _ => false

private theorem k24ValBeqFast_eq (a b : K24Val) : k24ValBeqFast a b = a.beq b := by
  cases a <;> cases b <;> first | rfl | exact kValBeqFast_eq _ _

@[expose] def kParamNextFast : KParamDesc → K24Val
  | .lane k => .base (.v128 (keccakSpecRoundFast k))
  | p => .base p.nextKVal

@[expose] def kExitNextFast : KExitDesc → K24Val
  | .lane k => .base (.v128 (keccakSpecRoundFast k))
  | e => .base e.nextKVal

private theorem kParamNextFast_eq (p : KParamDesc) : kParamNextFast p = .base p.nextKVal := by
  cases p <;> simp [kParamNextFast, KParamDesc.nextKVal, keccakSpecRoundFast_eq]

private theorem kExitNextFast_eq (e : KExitDesc) : kExitNextFast e = .base e.nextKVal := by
  cases e <;> simp [kExitNextFast, KExitDesc.nextKVal, keccakSpecRoundFast_eq]

@[expose] def checkFinalSlotsFast :
    List (BitVec 64 × Option Nat) → List (BitVec 64 × KExpr) → Bool
  | [], cur => cur.isEmpty
  | (off, optLane) :: rest, cur =>
    match slotPullFast off cur with
    | none => false
    | some (e, rem) =>
      (match optLane with | none => true | some k => kExprBeqFast e (keccakSpecRoundFast k)) &&
      checkFinalSlotsFast rest rem

@[expose] def k24ListBeq : List K24Val → List K24Val → Bool
  | [], [] => true
  | a :: xs, b :: ys => k24ValBeqFast a b && k24ListBeq xs ys
  | _, _ => false

private theorem k24ListBeq_eq : ∀ xs ys : List K24Val, k24ListBeq xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: xs, b :: ys => by
      change (k24ValBeqFast a b && k24ListBeq xs ys) = (a.beq b && (xs == ys))
      rw [k24ValBeqFast_eq, k24ListBeq_eq xs ys]

@[expose] def mkShlSome (n : Nat) (a : KExpr) : Option K24Val :=
  match n with | 0 => some (.base (.v128 (.shl2d 0 a))) | m + 1 => some (.base (.v128 (.shl2d (Nat.succ m) a)))

private theorem mkShlSome_eq (n : Nat) (a : KExpr) :
    mkShlSome n a = some (.base (.v128 (.shl2d n a))) := by
  cases n <;> rfl

@[expose] def mkUsraNatSome (n : Nat) (a b : KExpr) : Option K24Val :=
  match n with | 0 => mkUsraSome 0 a b | m + 1 => mkUsraSome (Nat.succ m) a b

private theorem mkUsraNatSome_eq (n : Nat) (a b : KExpr) :
    mkUsraNatSome n a b = some (.base (.v128 (mkUsra n a b))) := by
  cases n with
  | zero => exact mkUsraSome_eq 0 a b
  | succ m => exact mkUsraSome_eq (m + 1) a b

@[expose] def simKeccak24RawFast (r : RawId) (argIdxs : List VarId) (env : ChunkEnv K24Val) : Option K24Val :=
  match argIdxs with
  | [i, j] =>
    match env.getD i (.base (.const64 0#64)), env.getD j (.base (.const64 0#64)) with
    | .base (.v128 a), .base (.v128 b) =>
      match Nat.beq r 0x383 with
      | true => mkXorSome a b
      | false =>
        match Nat.beq r 0x323 with
        | true => some (.base (.v128 (.bic a b)))
        | false =>
          match Nat.beq r 0x343 with
          | true => mkOrSome a b
          | false =>
            match Nat.beq r 0x370 with
            | true => some (.base (.v128 (.add2d a b)))
            | false =>
              match Nat.ble 0x7800 r && Nat.blt r 0x8000 && Nat.beq (Nat.mod r 32) 2 with
              | true => mkUsraNatSome (Nat.sub 64 (Nat.div (Nat.sub r 0x7800) 32)) a b
              | false => none
    | _, _ => none
  | [i] =>
    match env.getD i (.base (.const64 0#64)) with
    | .base (.v128 a) =>
      match Nat.ble 0x6800 r && Nat.blt r 0x7000 && Nat.beq (Nat.mod r 32) 10 with
      | true => mkShlSome (Nat.div (Nat.sub r 0x6800) 32) a
      | false => none
    | .base .rcVal64 =>
      match Nat.beq r 0x137 with | true => some (.base (.v128 .rc)) | false => none
    | _ => none
  | _ => none

@[expose] def mkAbBvSome (x : BitVec 64) : Option K24Val :=
  match x with
  | ⟨⟨0, h⟩⟩ => some (.base (.ab ⟨⟨0, h⟩⟩))
  | ⟨⟨n + 1, h⟩⟩ => some (.base (.ab ⟨⟨Nat.succ n, h⟩⟩))

private theorem mkAbBvSome_eq (x : BitVec 64) : mkAbBvSome x = some (.base (.ab x)) := by
  rcases x with ⟨⟨_ | _, _⟩⟩ <;> rfl

@[expose] def mkConst64BvSome (x : BitVec 64) : Option K24Val :=
  match x with
  | ⟨⟨0, h⟩⟩ => some (.base (.const64 ⟨⟨0, h⟩⟩))
  | ⟨⟨n + 1, h⟩⟩ => some (.base (.const64 ⟨⟨Nat.succ n, h⟩⟩))

private theorem mkConst64BvSome_eq (x : BitVec 64) : mkConst64BvSome x = some (.base (.const64 x)) := by
  rcases x with ⟨⟨_ | _, _⟩⟩ <;> rfl

@[expose] def simKeccak24PureFast (op : CorePureOp) (argIdxs : List VarId) (env : ChunkEnv K24Val) : Option K24Val :=
  match argIdxs with
  | [] =>
    match op with
    | .const .w64 v => some (.base (.const64 v))
    | .const .w32 v => some (.const32 v)
    | .allocaAddr slot n => match Nat.beq slot 0 with | true => mkAbBvSome (BitVec.ofInt 64 n) | false => none
    | _ => none
  | [i] =>
    match op with
    | .zext .w32 .w64 =>
      match env.getD i (.base (.const64 0#64)) with
      | .const32 v => mkConst64BvSome (v.zeroExtend 64)
      | _ => none
    | .boolNot =>
      match env.getD i (.base (.const64 0#64)) with
      | .base (.cmpEqNext c) => some (.base (.cmpNeNext c))
      | .base (.cmpNeNext c) => some (.base (.cmpEqNext c))
      | _ => none
    | _ => none
  | [i, j] =>
    match op with
    | .bin .add .w64 =>
      match env.getD i (.base (.const64 0#64)), env.getD j (.base (.const64 0#64)) with
      | .base (.ab off), .base (.const64 c) | .base (.const64 c), .base (.ab off) =>
        mkAbBvSome (off + c)
      | .base .rcBase, .base .rcOff | .base .rcOff, .base .rcBase => some (.base .rcPtr)
      | .base .rcOff, .base (.const64 c) | .base (.const64 c), .base .rcOff =>
        match Nat.beq c.toNat 8 with | true => some (.base .rcOffNext) | false => none
      | _, _ => none
    | .bin .sub .w64 =>
      match env.getD i (.base (.const64 0#64)), env.getD j (.base (.const64 0#64)) with
      | .base .rcOffNext, .base (.const64 c) => some (.base (.subNext c))
      | _, _ => none
    | .cmp .eq .w64 =>
      match env.getD i (.base (.const64 0#64)), env.getD j (.base (.const64 0#64)) with
      | .base (.subNext c), .base (.const64 z) | .base (.const64 z), .base (.subNext c) =>
        match Nat.beq z.toNat 0 with | true => some (.base (.cmpEqNext c)) | false => none
      | .base .rcOffNext, .base (.const64 c) | .base (.const64 c), .base .rcOffNext => some (.base (.cmpEqNext c))
      | _, _ => none
    | .cmp .ne .w64 =>
      match env.getD i (.base (.const64 0#64)), env.getD j (.base (.const64 0#64)) with
      | .base (.subNext c), .base (.const64 z) | .base (.const64 z), .base (.subNext c) =>
        match Nat.beq z.toNat 0 with | true => some (.base (.cmpNeNext c)) | false => none
      | .base .rcOffNext, .base (.const64 c) | .base (.const64 c), .base .rcOffNext => some (.base (.cmpNeNext c))
      | _, _ => none
    | .cmp .slt .w64 =>
      match env.getD i (.base (.const64 0#64)), env.getD j (.base (.const64 0#64)) with
      | .base (.subNext c), .base (.const64 z) =>
        match Nat.beq z.toNat 0 with | true => some (.base (.cmpSltSub c)) | false => none
      | _, _ => none
    | .cmp .uge .w64 =>
      match env.getD i (.base (.const64 0#64)), env.getD j (.base (.const64 0#64)) with
      | .base .rcOffNext, .base (.const64 c) => some (.base (.cmpUgeNext c))
      | _, _ => none
    | .ovf .subS .w64 =>
      match env.getD i (.base (.const64 0#64)), env.getD j (.base (.const64 0#64)) with
      | .base .rcOffNext, .base (.const64 c) => some (.base (.ovfSubNext c))
      | _, _ => none
    | _ => none
  | _ => none

@[expose] def simKeccak24OpsFast :
    List Op → ChunkEnv K24Val → List (BitVec 64 × KExpr) →
      Option (ChunkEnv K24Val × List (BitVec 64 × KExpr))
  | [], env, slots => some (env, slots)
  | op :: rest, env, slots =>
    match op with
    | .pure pOp argIdxs =>
      match simKeccak24PureFast pOp argIdxs env with
      | some v => simKeccak24OpsFast rest (chunkEnvPushD env v) slots
      | none => none
    | .isaRaw r argIdxs =>
      match simKeccak24RawFast r argIdxs env with
      | some v => simKeccak24OpsFast rest (chunkEnvPushD env v) slots
      | none => none
    | .load .w64 addrIdx =>
      match env.getD addrIdx (.base (.const64 0#64)) with
      | .base .rcPtr => simKeccak24OpsFast rest (chunkEnvPushD env (.base .rcVal64)) slots
      | _ => none
    | .load .w128 addrIdx =>
      match env.getD addrIdx (.base (.const64 0#64)) with
      | .base (.ab off) =>
        match slotPullFast off slots with
        | some (e, _) => simKeccak24OpsFast rest (chunkEnvPushD env (.base (.v128 e))) slots
        | none => none
      | _ => none
    | .store .w128 addrIdx valIdx =>
      match env.getD addrIdx (.base (.const64 0#64)), env.getD valIdx (.base (.const64 0#64)) with
      | .base (.ab off), .base (.v128 eNew) =>
        match slotPullFast off slots with
        | some (_, rem) => simKeccak24OpsFast rest env ((off, eNew) :: rem)
        | none => none
      | _, _ => none
    | _ => none

@[expose] def slotsToNatD : List (BitVec 64 × KExpr) → List (Nat × KExpr)
  | [] => []
  | p :: rest =>
    match p.1.toNat with
    | 0 => match slotsToNatD rest with | [] => [(0, p.2)] | q :: qs => (0, p.2) :: q :: qs
    | m + 1 => match slotsToNatD rest with | [] => [(Nat.succ m, p.2)] | q :: qs => (Nat.succ m, p.2) :: q :: qs

private theorem slotsToNatD_eq (slots : List (BitVec 64 × KExpr)) :
    slotsToNatD slots = slots.map fun p => (p.1.toNat, p.2) := by
  induction slots with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons]
    dsimp only [slotsToNatD]
    rw [ih]
    cases hN : p.1.toNat <;> (dsimp only; cases rest <;> rfl)

@[expose] def slotLookupNat (off : Nat) : List (Nat × KExpr) → Option KExpr
  | [] => none
  | p :: rest => match Nat.beq p.1 off with | true => some p.2 | false => slotLookupNat off rest

private theorem slotLookupNat_eq (off : BitVec 64) (slots : List (BitVec 64 × KExpr)) :
    slotLookupNat off.toNat (slots.map fun p => (p.1.toNat, p.2)) = (slotPull off slots).map Prod.fst := by
  induction slots with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.map_cons]
    dsimp only [slotLookupNat, slotPull]
    have hEq : Nat.beq k.toNat off.toNat = (k == off) := rfl
    rw [hEq]
    cases h : (k == off) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      cases slotPull off rest <;> rfl

@[expose] def slotRemoveNatD (off : Nat) : List (Nat × KExpr) → Option (List (Nat × KExpr))
  | [] => none
  | p :: rest =>
    match Nat.beq p.1 off with
    | true => some rest
    | false => match slotRemoveNatD off rest with | none => none | some rem => some (p :: rem)

private theorem slotRemoveNatD_eq (off : BitVec 64) (slots : List (BitVec 64 × KExpr)) :
    slotRemoveNatD off.toNat (slots.map fun p => (p.1.toNat, p.2)) =
      (slotPull off slots).map fun q => q.2.map fun p => (p.1.toNat, p.2) := by
  induction slots with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨o, v⟩
    simp only [List.map_cons]
    dsimp only [slotRemoveNatD, slotPull]
    have hEq : Nat.beq o.toNat off.toNat = (o == off) := rfl
    rw [hEq]
    cases h : (o == off) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      cases slotPull off rest <;> rfl

@[expose] def slotPullNatD (off : Nat) : List (Nat × KExpr) → Option (KExpr × List (Nat × KExpr))
  | [] => none
  | p :: rest =>
    match Nat.beq p.1 off with
    | true => some (p.2, rest)
    | false => match slotPullNatD off rest with | none => none | some (e, rem) => some (e, p :: rem)

private theorem slotPullNatD_eq (off : BitVec 64) (slots : List (BitVec 64 × KExpr)) :
    slotPullNatD off.toNat (slots.map fun p => (p.1.toNat, p.2)) =
      (slotPull off slots).map fun q => (q.1, q.2.map fun p => (p.1.toNat, p.2)) := by
  induction slots with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨o, v⟩
    simp only [List.map_cons]
    dsimp only [slotPullNatD, slotPull]
    have hEq : Nat.beq o.toNat off.toNat = (o == off) := rfl
    rw [hEq]
    cases h : (o == off) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      cases slotPull off rest <;> rfl

@[expose] def checkFinalSlotsNat : List (BitVec 64 × Option Nat) → List (Nat × KExpr) → Bool
  | [], cur => cur.isEmpty
  | (off, optLane) :: rest, cur =>
    match slotPullNatD off.toNat cur with
    | none => false
    | some (e, rem) =>
      (match optLane with | none => true | some k => kExprBeqFast e (keccakSpecRoundFast k)) && checkFinalSlotsNat rest rem

private theorem checkFinalSlotsNat_eq (expected : List (BitVec 64 × Option Nat))
    (slots : List (BitVec 64 × KExpr)) :
    checkFinalSlotsNat expected (slots.map fun p => (p.1.toNat, p.2)) = checkFinalSlots expected slots := by
  induction expected generalizing slots with
  | nil => cases slots <;> rfl
  | cons p rest ih =>
    rcases p with ⟨off, optLane⟩
    dsimp only [checkFinalSlotsNat, checkFinalSlots]
    rw [slotPullNatD_eq]
    cases slotPull off slots with
    | none => rfl
    | some q =>
      rcases q with ⟨e, rem⟩
      dsimp only [Option.map]
      rw [ih rem]
      cases optLane with
      | none => rfl
      | some k => simp only [kExprBeqFast_eq, keccakSpecRoundFast_eq]; rfl

@[expose] def chunkEnvOfArgsGetD (src : ChunkEnv K24Val) :
    List VarId → ChunkEnv K24Val → ChunkEnv K24Val
  | [], acc => acc
  | i :: rest, acc =>
    match src.getD i (.base (.const64 0#64)) with
    | .const32 v =>
      match chunkEnvPushD acc (.const32 v) with
      | .c0 r => chunkEnvOfArgsGetD src rest (.c0 r)
      | .c1 a0 r => chunkEnvOfArgsGetD src rest (.c1 a0 r)
      | .c2 a0 a1 r => chunkEnvOfArgsGetD src rest (.c2 a0 a1 r)
      | .c3 a0 a1 a2 r => chunkEnvOfArgsGetD src rest (.c3 a0 a1 a2 r)
      | .c4 a0 a1 a2 a3 r => chunkEnvOfArgsGetD src rest (.c4 a0 a1 a2 a3 r)
      | .c5 a0 a1 a2 a3 a4 r => chunkEnvOfArgsGetD src rest (.c5 a0 a1 a2 a3 a4 r)
      | .c6 a0 a1 a2 a3 a4 a5 r => chunkEnvOfArgsGetD src rest (.c6 a0 a1 a2 a3 a4 a5 r)
      | .c7 a0 a1 a2 a3 a4 a5 a6 r => chunkEnvOfArgsGetD src rest (.c7 a0 a1 a2 a3 a4 a5 a6 r)
    | .base b =>
      match chunkEnvPushD acc (.base b) with
      | .c0 r => chunkEnvOfArgsGetD src rest (.c0 r)
      | .c1 a0 r => chunkEnvOfArgsGetD src rest (.c1 a0 r)
      | .c2 a0 a1 r => chunkEnvOfArgsGetD src rest (.c2 a0 a1 r)
      | .c3 a0 a1 a2 r => chunkEnvOfArgsGetD src rest (.c3 a0 a1 a2 r)
      | .c4 a0 a1 a2 a3 r => chunkEnvOfArgsGetD src rest (.c4 a0 a1 a2 a3 r)
      | .c5 a0 a1 a2 a3 a4 r => chunkEnvOfArgsGetD src rest (.c5 a0 a1 a2 a3 a4 r)
      | .c6 a0 a1 a2 a3 a4 a5 r => chunkEnvOfArgsGetD src rest (.c6 a0 a1 a2 a3 a4 a5 r)
      | .c7 a0 a1 a2 a3 a4 a5 a6 r => chunkEnvOfArgsGetD src rest (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem chunkEnvOfArgsGetD_eq (src : ChunkEnv K24Val) (argIdxs : List VarId)
    (acc : ChunkEnv K24Val) :
    chunkEnvOfArgsGetD src argIdxs acc =
      acc.pushList (argIdxs.map fun i => src.getD i (.base (.const64 0#64))) := by
  induction argIdxs generalizing acc with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, ChunkEnv.pushList]
    dsimp only [chunkEnvOfArgsGetD]
    cases hV : src.getD i (.base (.const64 0#64)) <;>
      (dsimp only; rw [chunkEnvPushD_eq]; cases acc.push _ <;> exact ih _)

@[expose] def k24ParamsMatchEnv (env : ChunkEnv K24Val) : List VarId → List KParamDesc → Bool
  | [], [] => true
  | i :: rest, p :: ps' => k24ValBeqFast (env.getD i (.base (.const64 0#64))) (kParamNextFast p) && k24ParamsMatchEnv env rest ps'
  | _, _ => false

private theorem k24ParamsMatchEnv_eq (env : ChunkEnv K24Val) (argIdxs : List VarId) (ps : List KParamDesc) :
    k24ParamsMatchEnv env argIdxs ps =
      ((argIdxs.map fun i => env.getD i (.base (.const64 0#64))) == ps.map (fun p => .base p.nextKVal)) := by
  induction argIdxs generalizing ps with
  | nil => cases ps <;> rfl
  | cons i rest ih =>
    cases ps with
    | nil => rfl
    | cons p ps' =>
      change (k24ValBeqFast (env.getD i (.base (.const64 0#64))) (kParamNextFast p) && k24ParamsMatchEnv env rest ps') =
        ((env.getD i (.base (.const64 0#64))).beq (.base p.nextKVal) &&
          ((rest.map fun i => env.getD i (.base (.const64 0#64))) == ps'.map (fun p => .base p.nextKVal)))
      rw [k24ValBeqFast_eq, kParamNextFast_eq, ih]

@[expose] def k24ExitMatchEnv (env : ChunkEnv K24Val) : List VarId → List KExitDesc → Bool
  | [], [] => true
  | i :: rest, e :: es' => k24ValBeqFast (env.getD i (.base (.const64 0#64))) (kExitNextFast e) && k24ExitMatchEnv env rest es'
  | _, _ => false

private theorem k24ExitMatchEnv_eq (env : ChunkEnv K24Val) (argIdxs : List VarId) (es : List KExitDesc) :
    k24ExitMatchEnv env argIdxs es =
      ((argIdxs.map fun i => env.getD i (.base (.const64 0#64))) == es.map (fun e => .base e.nextKVal)) := by
  induction argIdxs generalizing es with
  | nil => cases es <;> rfl
  | cons i rest ih =>
    cases es with
    | nil => rfl
    | cons e es' =>
      change (k24ValBeqFast (env.getD i (.base (.const64 0#64))) (kExitNextFast e) && k24ExitMatchEnv env rest es') =
        ((env.getD i (.base (.const64 0#64))).beq (.base e.nextKVal) &&
          ((rest.map fun i => env.getD i (.base (.const64 0#64))) == es'.map (fun e => .base e.nextKVal)))
      rw [k24ValBeqFast_eq, kExitNextFast_eq, ih]

@[expose] def simKeccak24PushVal (op : Op) (env : ChunkEnv K24Val) (slots : List (Nat × KExpr)) : Option K24Val :=
  match op with
  | .isaRaw r argIdxs => simKeccak24RawFast r argIdxs env
  | .pure pOp argIdxs => simKeccak24PureFast pOp argIdxs env
  | .load .w128 addrIdx =>
    match env.getD addrIdx (.base (.const64 0#64)) with
    | .base (.ab off) =>
      match slotLookupNat off.toNat slots with
      | some e => some (.base (.v128 e))
      | none => none
    | _ => none
  | .load .w64 addrIdx =>
    match env.getD addrIdx (.base (.const64 0#64)) with
    | .base .rcPtr => some (.base .rcVal64)
    | _ => none
  | _ => none

@[expose] def simKeccak24OpsChunk :
    Nat → List Op → ChunkEnv K24Val → List (Nat × KExpr) →
      Option (List Op × ChunkEnv K24Val × List (Nat × KExpr))
  | 0, ops, env, slots => some (ops, env, slots)
  | _, [], env, slots => some ([], env, slots)
  | n + 1, op :: rest, env, slots =>
    match op with
    | .store .w128 addrIdx valIdx =>
      match env.getD addrIdx (.base (.const64 0#64)), env.getD valIdx (.base (.const64 0#64)) with
      | .base (.ab off), .base (.v128 eNew) =>
        match slotRemoveNatD off.toNat slots with
        | none => none
        | some rem => simKeccak24OpsChunk n rest env ((off.toNat, eNew) :: rem)
      | _, _ => none
    | op =>
      match simKeccak24PushVal op env slots with
      | none => none
      | some v =>
        match chunkEnvPushD env v with
        | .c0 r => simKeccak24OpsChunk n rest (.c0 r) slots
        | .c1 a0 r => simKeccak24OpsChunk n rest (.c1 a0 r) slots
        | .c2 a0 a1 r => simKeccak24OpsChunk n rest (.c2 a0 a1 r) slots
        | .c3 a0 a1 a2 r => simKeccak24OpsChunk n rest (.c3 a0 a1 a2 r) slots
        | .c4 a0 a1 a2 a3 r => simKeccak24OpsChunk n rest (.c4 a0 a1 a2 a3 r) slots
        | .c5 a0 a1 a2 a3 a4 r => simKeccak24OpsChunk n rest (.c5 a0 a1 a2 a3 a4 r) slots
        | .c6 a0 a1 a2 a3 a4 a5 r => simKeccak24OpsChunk n rest (.c6 a0 a1 a2 a3 a4 a5 r) slots
        | .c7 a0 a1 a2 a3 a4 a5 a6 r => simKeccak24OpsChunk n rest (.c7 a0 a1 a2 a3 a4 a5 a6 r) slots

@[expose] def simKeccak24OpsDirect :
    List Op → ChunkEnv K24Val → List (Nat × KExpr) → Option (ChunkEnv K24Val × List (Nat × KExpr))
  | [], env, slots => some (env, slots)
  | op :: rest, env, slots =>
    match op with
    | .store .w128 addrIdx valIdx =>
      match env.getD addrIdx (.base (.const64 0#64)), env.getD valIdx (.base (.const64 0#64)) with
      | .base (.ab off), .base (.v128 eNew) =>
        match slotRemoveNatD off.toNat slots with
        | none => none
        | some rem => simKeccak24OpsDirect rest env ((off.toNat, eNew) :: rem)
      | _, _ => none
    | op =>
      match simKeccak24PushVal op env slots with
      | none => none
      | some v =>
        match chunkEnvPushD env v with
        | .c0 r => simKeccak24OpsDirect rest (.c0 r) slots
        | .c1 a0 r => simKeccak24OpsDirect rest (.c1 a0 r) slots
        | .c2 a0 a1 r => simKeccak24OpsDirect rest (.c2 a0 a1 r) slots
        | .c3 a0 a1 a2 r => simKeccak24OpsDirect rest (.c3 a0 a1 a2 r) slots
        | .c4 a0 a1 a2 a3 r => simKeccak24OpsDirect rest (.c4 a0 a1 a2 a3 r) slots
        | .c5 a0 a1 a2 a3 a4 r => simKeccak24OpsDirect rest (.c5 a0 a1 a2 a3 a4 r) slots
        | .c6 a0 a1 a2 a3 a4 a5 r => simKeccak24OpsDirect rest (.c6 a0 a1 a2 a3 a4 a5 r) slots
        | .c7 a0 a1 a2 a3 a4 a5 a6 r => simKeccak24OpsDirect rest (.c7 a0 a1 a2 a3 a4 a5 a6 r) slots

@[expose] def simKeccak24OpsNat :
    Nat → List Op → ChunkEnv K24Val → List (Nat × KExpr) → Option (ChunkEnv K24Val × List (Nat × KExpr))
  | 0, ops, env, slots => simKeccak24OpsDirect ops env slots
  | _, [], env, slots => some (env, slots)
  | fuel + 1, op :: rest, env, slots =>
    match simKeccak24OpsChunk 64 (op :: rest) env slots with
    | none => none
    | some (rest', env', slots') => simKeccak24OpsNat fuel rest' env' slots'

@[expose] def simKeccak24ChainLoop (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (hdrBid exitBid : BlockId)
    (cfg : KeccakLoopCfg) : Nat → BlockId → ChunkEnv K24Val → List (Nat × KExpr) → Bool
  | 0, _, _, _ => false
  | fuel + 1, bid, env, slots =>
    match blkTree.get? bid with
    | none => false
    | some blk =>
      match simKeccak24OpsNat 32 blk.ops env slots with
      | none => false
      | some (env', slots') =>
        match blk.term with
        | .br tgt argIdxs =>
          match chunkEnvOfArgsGetD env' argIdxs ChunkEnv.empty with
          | .c0 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel tgt (.c0 r) slots'
          | .c1 a0 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel tgt (.c1 a0 r) slots'
          | .c2 a0 a1 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel tgt (.c2 a0 a1 r) slots'
          | .c3 a0 a1 a2 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel tgt (.c3 a0 a1 a2 r) slots'
          | .c4 a0 a1 a2 a3 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel tgt (.c4 a0 a1 a2 a3 r) slots'
          | .c5 a0 a1 a2 a3 a4 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel tgt (.c5 a0 a1 a2 a3 a4 r) slots'
          | .c6 a0 a1 a2 a3 a4 a5 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel tgt (.c6 a0 a1 a2 a3 a4 a5 r) slots'
          | .c7 a0 a1 a2 a3 a4 a5 a6 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel tgt (.c7 a0 a1 a2 a3 a4 a5 a6 r) slots'
        | .condBr cIdx tBid tArgs fBid fArgs =>
          Nat.beq tBid hdrBid && Nat.beq fBid exitBid &&
          k24ValBeqFast (env'.getD cIdx (.base (.const64 0#64))) (.base (.cmpNeNext 0xc0#64)) &&
          k24ParamsMatchEnv env' tArgs cfg.params &&
          k24ExitMatchEnv env' fArgs cfg.exitArgs &&
          checkFinalSlotsNat cfg.outSlots slots'
        | _ => false

@[expose] def simKeccak24ChainFastEnv (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (hdrBid exitBid : BlockId) (cfg : KeccakLoopCfg)
    (fuel : Nat) (bid : BlockId) (env : ChunkEnv K24Val) (slots : List (Nat × KExpr)) : Bool :=
  match forceChunkEnvD env with
  | .c0 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel bid (.c0 r) slots
  | .c1 a0 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel bid (.c1 a0 r) slots
  | .c2 a0 a1 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel bid (.c2 a0 a1 r) slots
  | .c3 a0 a1 a2 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel bid (.c3 a0 a1 a2 r) slots
  | .c4 a0 a1 a2 a3 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel bid (.c4 a0 a1 a2 a3 r) slots
  | .c5 a0 a1 a2 a3 a4 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel bid (.c5 a0 a1 a2 a3 a4 r) slots
  | .c6 a0 a1 a2 a3 a4 a5 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel bid (.c6 a0 a1 a2 a3 a4 a5 r) slots
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => simKeccak24ChainLoop blkTree hdrBid exitBid cfg fuel bid (.c7 a0 a1 a2 a3 a4 a5 a6 r) slots

@[expose] def simKeccak24ChainFast (blkTree : ProofLib.Arm64.V4.IdxTree V4Block) (hdrBid exitBid : BlockId) (cfg : KeccakLoopCfg)
    (fuel : Nat) (bid : BlockId) (env : ChunkEnv K24Val) (slots : List (BitVec 64 × KExpr)) : Bool :=
  match blkTree with
  | .empty =>
    match slotsToNatD slots with
    | [] => simKeccak24ChainFastEnv .empty hdrBid exitBid cfg fuel bid env []
    | p :: ps => simKeccak24ChainFastEnv .empty hdrBid exitBid cfg fuel bid env (p :: ps)
  | .leaf v =>
    match slotsToNatD slots with
    | [] => simKeccak24ChainFastEnv (.leaf v) hdrBid exitBid cfg fuel bid env []
    | p :: ps => simKeccak24ChainFastEnv (.leaf v) hdrBid exitBid cfg fuel bid env (p :: ps)
  | .node s l r =>
    match slotsToNatD slots with
    | [] => simKeccak24ChainFastEnv (.node s l r) hdrBid exitBid cfg fuel bid env []
    | p :: ps => simKeccak24ChainFastEnv (.node s l r) hdrBid exitBid cfg fuel bid env (p :: ps)

private theorem slotPullFast_eq {α : Type} (off : BitVec 64) :
    ∀ slots : List (BitVec 64 × α), slotPullFast off slots = slotPull off slots
  | [] => rfl
  | (k, v) :: rest => by
      change (match Nat.beq k.toNat off.toNat with | true => some (v, rest) | false => match slotPullFast off rest with | some (v', rem) => some (v', (k, v) :: rem) | none => none) =
        (if k == off then some (v, rest) else (slotPull off rest).map fun p => (p.1, (k, v) :: p.2))
      have hEq : Nat.beq k.toNat off.toNat = (k == off) := rfl
      rw [hEq]
      cases h : (k == off) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, slotPullFast_eq off rest]
        cases slotPull off rest <;> rfl

private theorem checkFinalSlotsFast_eq :
    ∀ (spec : List (BitVec 64 × Option Nat)) (cur : List (BitVec 64 × KExpr)),
      checkFinalSlotsFast spec cur = checkFinalSlots spec cur
  | [], _ => rfl
  | (off, optLane) :: rest, cur => by
      change (match slotPullFast off cur with | none => false | some (e, rem) => (match optLane with | none => true | some k => kExprBeqFast e (keccakSpecRoundFast k)) && checkFinalSlotsFast rest rem) =
        checkFinalSlots ((off, optLane) :: rest) cur
      dsimp only [checkFinalSlots]
      rw [slotPullFast_eq]
      cases slotPull off cur with
      | none => rfl
      | some p =>
          rcases p with ⟨e, rem⟩; dsimp only
          rw [checkFinalSlotsFast_eq rest rem]
          cases optLane with
          | none => rfl
          | some k => simp only [kExprBeqFast_eq, keccakSpecRoundFast_eq]; rfl

private theorem nat_beq_eq_beq (a b : Nat) : Nat.beq a b = (a == b) := rfl

private theorem bv64_toNat_beq_eq (a b : BitVec 64) : Nat.beq a.toNat b.toNat = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a.toNat ≠ b.toNat := fun ht => h (BitVec.eq_of_toNat_eq ht)
    simp [MlKemV5SymEngine.nat_beq_false hne, beq_false_of_ne h]

private theorem simKeccakRaw_none_of_not_2 {r : RawId} {args : List KVal}
    (h1 : args.length ≠ 1) (h2 : args.length ≠ 2) : simKeccakRaw r args = none := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · unfold simKeccakRaw; simp only [ite_self]
  · exact absurd rfl h1
  · exact absurd rfl h2
  · unfold simKeccakRaw; simp only [ite_self]

private theorem simKeccak24RawFast_2_v128_eq (r : RawId) (a b : KExpr) :
    (match Nat.beq r 0x383 with
    | true => mkXorSome a b
    | false =>
      match Nat.beq r 0x323 with
      | true => some (.base (.v128 (.bic a b)))
      | false =>
        match Nat.beq r 0x343 with
        | true => mkOrSome a b
        | false =>
          match Nat.beq r 0x370 with
          | true => some (.base (.v128 (.add2d a b)))
          | false =>
            match Nat.ble 0x7800 r && Nat.blt r 0x8000 && Nat.beq (Nat.mod r 32) 2 with
            | true => mkUsraNatSome (Nat.sub 64 (Nat.div (Nat.sub r 0x7800) 32)) a b
            | false => none) =
      (simKeccakRaw r [.v128 a, .v128 b]).map K24Val.base := by
  have hMod2 : Nat.beq (Nat.mod r 32) 2 = (r % 32 == 2) := rfl
  unfold simKeccakRaw
  by_cases h1 : r = 0x137; · subst h1; rfl
  by_cases h2 : r = 0x383; · subst h2; dsimp only; rw [mkXorSome_eq]; rfl
  by_cases h3 : r = 0x323; · subst h3; rfl
  by_cases h4 : r = 0x343; · subst h4; dsimp only; rw [mkOrSome_eq]; rfl
  by_cases h5 : r = 0x370; · subst h5; rfl
  simp only [MlKemV5SymEngine.nat_beq_false h2, MlKemV5SymEngine.nat_beq_false h3,
    MlKemV5SymEngine.nat_beq_false h4, MlKemV5SymEngine.nat_beq_false h5,
    beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5,
    Bool.false_eq_true, ↓reduceIte, hMod2]
  by_cases hsh : (Nat.ble 0x6800 r && Nat.blt r 0x7000 && (r % 32 == 10)) = true
  · have hno : (Nat.ble 0x7800 r && Nat.blt r 0x8000 && (r % 32 == 2)) = false := by
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hsh
      simp [Bool.eq_false_iff, Nat.ble_eq, Nat.blt_eq]; omega
    simp only [hsh, hno, ↓reduceIte]; rfl
  · have hshF := Bool.eq_false_iff.mpr hsh
    simp only [hshF, Bool.false_eq_true, ↓reduceIte]
    cases hu : (Nat.ble 0x7800 r && Nat.blt r 0x8000 && (r % 32 == 2)) with
    | false => rfl
    | true => dsimp only; rw [mkUsraNatSome_eq]; rfl

private theorem simKeccak24RawFast_eq (r : RawId) (argIdxs : List VarId) (fe : ChunkEnv K24Val) :
    simKeccak24RawFast r argIdxs fe =
      simKeccak24Raw r (argIdxs.map fun i => fe.getD i (.base (.const64 0#64))) := by
  have hMod10 : Nat.beq (Nat.mod r 32) 10 = (r % 32 == 10) := rfl
  rcases argIdxs with _ | ⟨i, _ | ⟨j, _ | ⟨k, ks⟩⟩⟩
  · unfold simKeccak24RawFast simKeccak24Raw
    simp only [List.map_nil, List.mapM_nil, pure]
    rw [simKeccakRaw_none_of_not_2 (by decide) (by decide)]; rfl
  · unfold simKeccak24RawFast simKeccak24Raw
    simp only [List.map_cons, List.map_nil]
    cases fe.getD i (.base (.const64 0#64)) with
    | const32 _ => rfl
    | base kv =>
      simp only [List.mapM_cons, List.mapM_nil, pure, bind, Option.bind_some]
      cases kv with
      | v128 a =>
        unfold simKeccakRaw
        by_cases h1 : r = 0x137; · subst h1; rfl
        by_cases h2 : r = 0x383; · subst h2; rfl
        by_cases h3 : r = 0x323; · subst h3; rfl
        by_cases h4 : r = 0x343; · subst h4; rfl
        by_cases h5 : r = 0x370; · subst h5; rfl
        simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5,
          Bool.false_eq_true, ↓reduceIte, hMod10]
        cases hsh : (Nat.ble 0x6800 r && Nat.blt r 0x7000 && (r % 32 == 10)) with
        | true => dsimp only; rw [mkShlSome_eq]; rfl
        | false =>
          dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
          cases (Nat.ble 0x7800 r && Nat.blt r 0x8000 && (r % 32 == 2)) <;> rfl
      | rcVal64 =>
        unfold simKeccakRaw
        by_cases h1 : r = 0x137
        · subst h1; rfl
        · simp only [MlKemV5SymEngine.nat_beq_false h1, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, ite_self]; rfl
      | _ => unfold simKeccakRaw; simp only [ite_self]; rfl
  · unfold simKeccak24RawFast simKeccak24Raw
    simp only [List.map_cons, List.map_nil]
    cases fe.getD i (.base (.const64 0#64)) with
    | const32 _ => rfl
    | base kv1 =>
      cases fe.getD j (.base (.const64 0#64)) with
      | const32 _ => cases kv1 <;> rfl
      | base kv2 =>
        simp only [List.mapM_cons, List.mapM_nil, pure, bind, Option.bind_some]
        cases kv1 with
        | v128 a =>
          cases kv2 with
          | v128 b => exact simKeccak24RawFast_2_v128_eq r a b
          | _ => unfold simKeccakRaw; simp only [ite_self]; rfl
        | _ => unfold simKeccakRaw; simp only [ite_self]; rfl
  · unfold simKeccak24RawFast simKeccak24Raw
    simp only [List.map_cons]
    cases fe.getD i (.base (.const64 0#64)) with
    | const32 _ => rfl
    | base kv1 =>
      cases fe.getD j (.base (.const64 0#64)) with
      | const32 _ => rfl
      | base kv2 =>
        cases fe.getD k (.base (.const64 0#64)) with
        | const32 _ => rfl
        | base kv3 =>
          cases hM : List.mapM (fun | .base v => some v | .const32 _ => none) (ks.map fun idx => fe.getD idx (.base (.const64 0#64))) with
          | none => simp [List.mapM_cons, hM]
          | some vs =>
            simp only [List.mapM_cons, hM, pure, bind, Option.bind_some]
            rw [simKeccakRaw_none_of_not_2 (by simp) (by simp)]; rfl

private theorem simKeccak24PureFast_eq (op : CorePureOp) (argIdxs : List VarId) (fe : ChunkEnv K24Val) :
    simKeccak24PureFast op argIdxs fe =
      simKeccak24Pure op (argIdxs.map fun i => fe.getD i (.base (.const64 0#64))) := by
  have hNoneOf : ∀ (xs : List K24Val),
      (∀ w v, op = .const w v → xs ≠ []) →
      (∀ w1 w2, op = .zext w1 w2 → ∀ v, xs ≠ [.const32 v]) →
      xs.mapM (fun | .base v => some v | .const32 _ => none) = none →
      simKeccak24Pure op xs = none := by
    intro xs h1 h2 hM
    unfold simKeccak24Pure
    cases op with
    | const w v =>
      cases w with
      | w32 => cases xs with | nil => exact absurd rfl (h1 .w32 v rfl) | cons _ _ => simp [hM]
      | _ => simp [hM]
    | zext w1 w2 =>
      cases w1 with
      | w32 =>
        cases w2 with
        | w64 =>
          cases xs with
          | nil => simp [hM]
          | cons x tl =>
            cases tl with
            | cons _ _ => simp [hM]
            | nil => cases x with | base _ => simp [hM] | const32 v => exact absurd rfl (h2 .w32 .w64 rfl v)
        | _ => simp [hM]
      | _ => simp [hM]
    | _ => simp [hM]
  have hMatchIte : ∀ {α : Type} (b : Bool) (t f : α),
      (match b with | true => t | false => f) = (if b = true then t else f) := fun b _ _ => by cases b <;> rfl
  rcases argIdxs with _ | ⟨i, _ | ⟨j, _ | ⟨k, ks⟩⟩⟩
  · unfold simKeccak24PureFast simKeccak24Pure simKeccakPure
    cases op with
    | const w _ => cases w <;> rfl
    | zext w1 w2 => cases w1 <;> cases w2 <;> rfl
    | allocaAddr slot n =>
      by_cases hs : slot = 0
      · subst hs; dsimp only; rw [mkAbBvSome_eq]; rfl
      · simp [MlKemV5SymEngine.nat_beq_false hs, hs]
    | bin bop w => cases bop <;> cases w <;> rfl
    | cmp p w => cases p <;> cases w <;> rfl
    | ovf p w => cases p <;> cases w <;> rfl
    | _ => rfl
  · unfold simKeccak24PureFast simKeccak24Pure
    simp only [List.map_cons, List.map_nil]
    cases op with
    | zext w1 w2 =>
      cases w1 with
      | w32 =>
        cases w2 with
        | w64 =>
          cases fe.getD i (.base (.const64 0#64)) with
          | const32 v => dsimp only; rw [mkConst64BvSome_eq]
          | base _ => rfl
        | _ => cases fe.getD i (.base (.const64 0#64)) <;> rfl
      | _ => cases fe.getD i (.base (.const64 0#64)) <;> rfl
    | boolNot =>
      cases fe.getD i (.base (.const64 0#64)) with
      | const32 _ => rfl
      | base kv => cases kv <;> rfl
    | const w _ => cases w <;> cases fe.getD i (.base (.const64 0#64)) <;> rfl
    | allocaAddr _ _ => cases fe.getD i (.base (.const64 0#64)) <;> simp [simKeccakPure]
    | bin bop w => cases fe.getD i (.base (.const64 0#64)) with | const32 _ => rfl | base _ => cases bop <;> cases w <;> simp [simKeccakPure]
    | cmp p w => cases fe.getD i (.base (.const64 0#64)) with | const32 _ => rfl | base _ => cases p <;> cases w <;> simp [simKeccakPure]
    | ovf p w => cases fe.getD i (.base (.const64 0#64)) with | const32 _ => rfl | base _ => cases p <;> cases w <;> simp [simKeccakPure]
    | _ => cases fe.getD i (.base (.const64 0#64)) <;> rfl
  · simp only [List.map_cons, List.map_nil]
    have h8 : ∀ c : BitVec 64, Nat.beq c.toNat 8 = (c == 8#64) := fun c => bv64_toNat_beq_eq c 8#64
    have h0 : ∀ c : BitVec 64, Nat.beq c.toNat 0 = (c == 0#64) := fun c => bv64_toNat_beq_eq c 0#64
    cases hi : fe.getD i (.base (.const64 0#64)) with
    | const32 _ =>
      rw [hNoneOf _ (by simp) (by simp) (by simp)]
      cases op with
      | bin bop w => cases bop <;> cases w <;> simp [simKeccak24PureFast, hi]
      | cmp p w => cases p <;> cases w <;> simp [simKeccak24PureFast, hi]
      | ovf p w => cases p <;> cases w <;> simp [simKeccak24PureFast, hi]
      | _ => rfl
    | base a =>
      cases hj : fe.getD j (.base (.const64 0#64)) with
      | const32 _ =>
        rw [hNoneOf _ (by simp) (by simp) (by simp)]
        cases op with
        | bin bop w => cases bop <;> cases w <;> simp [simKeccak24PureFast, hi, hj]
        | cmp p w => cases p <;> cases w <;> simp [simKeccak24PureFast, hi, hj]
        | ovf p w => cases p <;> cases w <;> simp [simKeccak24PureFast, hi, hj]
        | _ => rfl
      | base b =>
        unfold simKeccak24PureFast simKeccak24Pure
        rw [hi, hj]
        have hM2 : List.mapM (fun | .base v => some v | .const32 _ => none) [K24Val.base a, K24Val.base b] = some [a, b] := rfl
        cases op with
        | bin bop w =>
          cases w with
          | w64 =>
            cases bop with
            | add =>
              cases a <;> cases b <;> first
                | rfl
                | (dsimp only; rw [mkAbBvSome_eq]; rfl)
                | (simp only [hM2, simKeccakPure, h8, hMatchIte]; split <;> rfl)
            | sub => cases a with | rcOffNext => cases b <;> rfl | _ => rfl
            | _ => rfl
          | _ => cases bop <;> rfl
        | cmp p w =>
          cases w with
          | w64 =>
            cases p with
            | eq =>
              cases a with
              | subNext c => cases b with | const64 z => simp only [hM2, simKeccakPure, h0, hMatchIte]; split <;> rfl | _ => rfl
              | const64 z => cases b with | subNext c => simp only [hM2, simKeccakPure, h0, hMatchIte]; split <;> rfl | rcOffNext => rfl | _ => rfl
              | rcOffNext => cases b <;> rfl
              | _ => rfl
            | ne =>
              cases a with
              | subNext c => cases b with | const64 z => simp only [hM2, simKeccakPure, h0, hMatchIte]; split <;> rfl | _ => rfl
              | const64 z => cases b with | subNext c => simp only [hM2, simKeccakPure, h0, hMatchIte]; split <;> rfl | rcOffNext => rfl | _ => rfl
              | rcOffNext => cases b <;> rfl
              | _ => rfl
            | slt =>
              cases a with
              | subNext c => cases b with | const64 z => simp only [hM2, simKeccakPure, h0, hMatchIte]; split <;> rfl | _ => rfl
              | _ => rfl
            | uge => cases a with | rcOffNext => cases b <;> rfl | _ => rfl
            | _ => rfl
          | _ => cases p <;> rfl
        | ovf p w =>
          cases w with
          | w64 => cases p with | subS => (cases a with | rcOffNext => cases b <;> rfl | _ => rfl) | _ => rfl
          | _ => cases p <;> rfl
        | zext w1 w2 => cases w1 <;> cases w2 <;> simp [hM2, simKeccakPure]
        | allocaAddr _ _ => simp [hM2, simKeccakPure]
        | const w _ => cases w <;> simp [hM2, simKeccakPure]
        | _ => simp [hM2, simKeccakPure]
  · unfold simKeccak24PureFast
    simp only [List.map_cons]
    cases hi : fe.getD i (.base (.const64 0#64)) with
    | const32 _ => exact (hNoneOf _ (by simp) (by simp) (by simp)).symm
    | base v1 =>
      cases hj : fe.getD j (.base (.const64 0#64)) with
      | const32 _ => exact (hNoneOf _ (by simp) (by simp) (by simp)).symm
      | base v2 =>
        cases hk : fe.getD k (.base (.const64 0#64)) with
        | const32 _ => exact (hNoneOf _ (by simp) (by simp) (by simp)).symm
        | base v3 =>
          cases hM : List.mapM (fun | .base v => some v | .const32 _ => none) (ks.map fun idx => fe.getD idx (.base (.const64 0#64))) with
          | none => exact (hNoneOf _ (by simp) (by simp) (by simp [List.mapM_cons, hM])).symm
          | some vs =>
            have hM' : List.mapM (fun | .base v => some v | .const32 _ => none)
                (.base v1 :: .base v2 :: .base v3 :: ks.map fun idx => fe.getD idx (.base (.const64 0#64))) = some (v1 :: v2 :: v3 :: vs) := by
              simp [List.mapM_cons, hM]
            unfold simKeccak24Pure
            cases op with
            | const w _ => cases w <;> simp [hM', simKeccakPure]
            | zext w1 w2 => cases w1 <;> cases w2 <;> simp [hM', simKeccakPure]
            | allocaAddr _ _ => simp [hM', simKeccakPure]
            | bin bop w => cases bop <;> cases w <;> simp [hM', simKeccakPure]
            | cmp p w => cases p <;> cases w <;> simp [hM', simKeccakPure]
            | ovf p w => cases p <;> cases w <;> simp [hM', simKeccakPure]
            | _ => simp [hM', simKeccakPure]

private theorem k24EnvGet_eq_getD (env : List K24Val) (i : Nat) :
    k24EnvGet env i = env.getD i (.base (.const64 0#64)) := by
  induction env generalizing i with
  | nil => rfl
  | cons v rest ih => cases i with | zero => rfl | succ j => exact ih j

private theorem simKeccak24OpsDirect_eq :
    ∀ (ops : List Op) {fe : ChunkEnv K24Val} {env : List K24Val} (slots : List (BitVec 64 × KExpr)),
      ChunkEnv.Equiv fe env →
      match simKeccak24Ops ops env slots with
      | none => simKeccak24OpsDirect ops fe (slots.map fun p => (p.1.toNat, p.2)) = none
      | some (env', sl') =>
        ∃ fe', ChunkEnv.Equiv fe' env' ∧
          simKeccak24OpsDirect ops fe (slots.map fun p => (p.1.toNat, p.2)) =
            some (fe', sl'.map fun p => (p.1.toNat, p.2))
  | [], fe, _, _, hE => ⟨fe, hE, rfl⟩
  | op :: rest, fe, env, slots, hE => by
      have hGet : ∀ i, fe.getD i (.base (.const64 0#64)) = k24EnvGet env i := fun i =>
        (ChunkEnv.equiv_getD hE i _).trans (k24EnvGet_eq_getD env i).symm
      have hMap : ∀ xs : List VarId, xs.map (fun i => fe.getD i (.base (.const64 0#64))) = xs.map (k24EnvGet env) :=
        fun xs => List.map_congr_left fun i _ => hGet i
      have hPushRec : ∀ (v : K24Val),
          match simKeccak24Ops rest (v :: env) slots with
          | none =>
            (match chunkEnvPushD fe v with
            | .c0 r => simKeccak24OpsDirect rest (.c0 r) (slots.map fun p => (p.1.toNat, p.2))
            | .c1 a0 r => simKeccak24OpsDirect rest (.c1 a0 r) (slots.map fun p => (p.1.toNat, p.2))
            | .c2 a0 a1 r => simKeccak24OpsDirect rest (.c2 a0 a1 r) (slots.map fun p => (p.1.toNat, p.2))
            | .c3 a0 a1 a2 r => simKeccak24OpsDirect rest (.c3 a0 a1 a2 r) (slots.map fun p => (p.1.toNat, p.2))
            | .c4 a0 a1 a2 a3 r => simKeccak24OpsDirect rest (.c4 a0 a1 a2 a3 r) (slots.map fun p => (p.1.toNat, p.2))
            | .c5 a0 a1 a2 a3 a4 r => simKeccak24OpsDirect rest (.c5 a0 a1 a2 a3 a4 r) (slots.map fun p => (p.1.toNat, p.2))
            | .c6 a0 a1 a2 a3 a4 a5 r => simKeccak24OpsDirect rest (.c6 a0 a1 a2 a3 a4 a5 r) (slots.map fun p => (p.1.toNat, p.2))
            | .c7 a0 a1 a2 a3 a4 a5 a6 r => simKeccak24OpsDirect rest (.c7 a0 a1 a2 a3 a4 a5 a6 r) (slots.map fun p => (p.1.toNat, p.2))) = none
          | some (env', sl') =>
            ∃ fe', ChunkEnv.Equiv fe' env' ∧
              (match chunkEnvPushD fe v with
              | .c0 r => simKeccak24OpsDirect rest (.c0 r) (slots.map fun p => (p.1.toNat, p.2))
              | .c1 a0 r => simKeccak24OpsDirect rest (.c1 a0 r) (slots.map fun p => (p.1.toNat, p.2))
              | .c2 a0 a1 r => simKeccak24OpsDirect rest (.c2 a0 a1 r) (slots.map fun p => (p.1.toNat, p.2))
              | .c3 a0 a1 a2 r => simKeccak24OpsDirect rest (.c3 a0 a1 a2 r) (slots.map fun p => (p.1.toNat, p.2))
              | .c4 a0 a1 a2 a3 r => simKeccak24OpsDirect rest (.c4 a0 a1 a2 a3 r) (slots.map fun p => (p.1.toNat, p.2))
              | .c5 a0 a1 a2 a3 a4 r => simKeccak24OpsDirect rest (.c5 a0 a1 a2 a3 a4 r) (slots.map fun p => (p.1.toNat, p.2))
              | .c6 a0 a1 a2 a3 a4 a5 r => simKeccak24OpsDirect rest (.c6 a0 a1 a2 a3 a4 a5 r) (slots.map fun p => (p.1.toNat, p.2))
              | .c7 a0 a1 a2 a3 a4 a5 a6 r => simKeccak24OpsDirect rest (.c7 a0 a1 a2 a3 a4 a5 a6 r) (slots.map fun p => (p.1.toNat, p.2))) =
                some (fe', sl'.map fun p => (p.1.toNat, p.2)) := fun v => by
        have hM : (match chunkEnvPushD fe v with
          | .c0 r => simKeccak24OpsDirect rest (.c0 r) (slots.map fun p => (p.1.toNat, p.2))
          | .c1 a0 r => simKeccak24OpsDirect rest (.c1 a0 r) (slots.map fun p => (p.1.toNat, p.2))
          | .c2 a0 a1 r => simKeccak24OpsDirect rest (.c2 a0 a1 r) (slots.map fun p => (p.1.toNat, p.2))
          | .c3 a0 a1 a2 r => simKeccak24OpsDirect rest (.c3 a0 a1 a2 r) (slots.map fun p => (p.1.toNat, p.2))
          | .c4 a0 a1 a2 a3 r => simKeccak24OpsDirect rest (.c4 a0 a1 a2 a3 r) (slots.map fun p => (p.1.toNat, p.2))
          | .c5 a0 a1 a2 a3 a4 r => simKeccak24OpsDirect rest (.c5 a0 a1 a2 a3 a4 r) (slots.map fun p => (p.1.toNat, p.2))
          | .c6 a0 a1 a2 a3 a4 a5 r => simKeccak24OpsDirect rest (.c6 a0 a1 a2 a3 a4 a5 r) (slots.map fun p => (p.1.toNat, p.2))
          | .c7 a0 a1 a2 a3 a4 a5 a6 r => simKeccak24OpsDirect rest (.c7 a0 a1 a2 a3 a4 a5 a6 r) (slots.map fun p => (p.1.toNat, p.2))) =
          simKeccak24OpsDirect rest (fe.push v) (slots.map fun p => (p.1.toNat, p.2)) := by
          rw [chunkEnvPushD_eq]; cases fe.push v <;> rfl
        have hRec := simKeccak24OpsDirect_eq rest slots (ChunkEnv.equiv_push hE v)
        cases hS : simKeccak24Ops rest (v :: env) slots with
        | none => rw [hS] at hRec; dsimp only at hRec ⊢; exact hM.trans hRec
        | some p => rw [hS] at hRec; rcases p with ⟨env', sl'⟩; rcases hRec with ⟨fe', hE', hEq⟩; exact ⟨fe', hE', hM.trans hEq⟩
      cases op with
      | pure pOp argIdxs =>
        dsimp only [simKeccak24OpsDirect, simKeccak24PushVal, simKeccak24Ops]
        rw [simKeccak24PureFast_eq, hMap]
        cases simKeccak24Pure pOp (argIdxs.map (k24EnvGet env)) with
        | none => rfl
        | some v => exact hPushRec v
      | isaRaw r argIdxs =>
        dsimp only [simKeccak24OpsDirect, simKeccak24PushVal, simKeccak24Ops]
        rw [simKeccak24RawFast_eq, hMap]
        cases simKeccak24Raw r (argIdxs.map (k24EnvGet env)) with
        | none => rfl
        | some v => exact hPushRec v
      | load w addrIdx =>
        cases w with
        | w64 =>
          dsimp only [simKeccak24OpsDirect, simKeccak24PushVal, simKeccak24Ops]; rw [hGet]
          cases k24EnvGet env addrIdx with
          | const32 _ => rfl
          | base kv =>
            cases kv with
            | rcPtr => exact hPushRec (.base .rcVal64)
            | _ => rfl
        | w128 =>
          dsimp only [simKeccak24OpsDirect, simKeccak24PushVal, simKeccak24Ops]; rw [hGet]
          cases k24EnvGet env addrIdx with
          | const32 _ => rfl
          | base kv =>
            cases kv with
            | ab off =>
              dsimp only; rw [slotLookupNat_eq]
              cases slotPull off slots with
              | none => rfl
              | some p => exact hPushRec (.base (.v128 p.1))
            | _ => rfl
        | _ => rfl
      | store w addrIdx valIdx =>
        cases w with
        | w128 =>
          dsimp only [simKeccak24OpsDirect, simKeccak24Ops]; rw [hGet, hGet]
          cases k24EnvGet env addrIdx with
          | const32 _ => rfl
          | base kv1 =>
            cases kv1 with
            | ab off =>
              cases k24EnvGet env valIdx with
              | const32 _ => rfl
              | base kv2 =>
                cases kv2 with
                | v128 eNew =>
                  dsimp only; rw [slotRemoveNatD_eq]
                  cases slotPull off slots with
                  | none => rfl
                  | some p => exact simKeccak24OpsDirect_eq rest ((off, eNew) :: p.2) hE
                | _ => rfl
            | _ => rfl
        | _ => rfl
      | _ => rfl

private theorem simKeccak24OpsChunk_compose :
    ∀ (n : Nat) (ops : List Op) (env : ChunkEnv K24Val) (slots : List (Nat × KExpr)),
      (match simKeccak24OpsChunk n ops env slots with
      | none => none
      | some (rest', env', slots') => simKeccak24OpsDirect rest' env' slots') =
      simKeccak24OpsDirect ops env slots
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | n + 1, op :: rest, env, slots => by
    cases op with
    | store w addrIdx valIdx =>
      cases w with
      | w128 =>
        dsimp only [simKeccak24OpsChunk, simKeccak24OpsDirect]
        cases env.getD addrIdx (.base (.const64 0#64)) with
        | const32 _ => rfl
        | base kv1 =>
          cases kv1 with
          | ab off =>
            cases env.getD valIdx (.base (.const64 0#64)) with
            | const32 _ => rfl
            | base kv2 =>
              cases kv2 with
              | v128 eNew =>
                dsimp only
                cases slotRemoveNatD off.toNat slots with
                | none => rfl
                | some rem => exact simKeccak24OpsChunk_compose n rest env ((off.toNat, eNew) :: rem)
              | _ => rfl
          | _ => rfl
      | _ =>
        dsimp only [simKeccak24OpsChunk, simKeccak24OpsDirect]
        cases simKeccak24PushVal (.store _ addrIdx valIdx) env slots with
        | none => rfl
        | some v => dsimp only; cases chunkEnvPushD env v <;> exact simKeccak24OpsChunk_compose n rest _ slots
    | _ =>
      dsimp only [simKeccak24OpsChunk, simKeccak24OpsDirect]
      cases simKeccak24PushVal _ env slots with
      | none => rfl
      | some v => dsimp only; cases chunkEnvPushD env v <;> exact simKeccak24OpsChunk_compose n rest _ slots

private theorem simKeccak24OpsNat_eq_direct :
    ∀ (fuel : Nat) (ops : List Op) (env : ChunkEnv K24Val) (slots : List (Nat × KExpr)),
      simKeccak24OpsNat fuel ops env slots = simKeccak24OpsDirect ops env slots
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | fuel + 1, op :: rest, env, slots => by
    dsimp only [simKeccak24OpsNat]
    have hC := simKeccak24OpsChunk_compose 64 (op :: rest) env slots
    cases h : simKeccak24OpsChunk 64 (op :: rest) env slots with
    | none => rw [h] at hC; exact hC
    | some q =>
      rw [h] at hC; rcases q with ⟨rest', env', slots'⟩
      dsimp only at hC ⊢
      exact (simKeccak24OpsNat_eq_direct fuel rest' env' slots').trans hC

private theorem simKeccak24ChainLoop_eq (fn : V4Fn) (hdrBid exitBid : BlockId) (cfg : KeccakLoopCfg) :
    ∀ (fuel : Nat) (bid : BlockId) {fe : ChunkEnv K24Val} {env : List K24Val} (slots : List (BitVec 64 × KExpr)),
      ChunkEnv.Equiv fe env →
      simKeccak24ChainLoop (idxTreeOfList fn.blocks) hdrBid exitBid cfg fuel bid fe (slots.map fun p => (p.1.toNat, p.2)) =
        simKeccak24Chain fn hdrBid exitBid cfg fuel bid env slots
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, bid, fe, env, slots, hE => by
      dsimp only [simKeccak24ChainLoop, simKeccak24Chain]
      rw [get?_idxTreeOfList]
      cases fn.blocks[bid]? with
      | none => rfl
      | some blk =>
        dsimp only
        rw [simKeccak24OpsNat_eq_direct]
        have hSim := simKeccak24OpsDirect_eq blk.ops slots hE
        cases h2 : simKeccak24Ops blk.ops env slots with
        | none => rw [h2] at hSim; dsimp only at hSim; rw [hSim]
        | some p2 =>
          rw [h2] at hSim; rcases p2 with ⟨env', sl'⟩; rcases hSim with ⟨fe', hE', hEq⟩
          rw [hEq]; dsimp only
          have hGet : ∀ i, fe'.getD i (.base (.const64 0#64)) = k24EnvGet env' i := fun i =>
            (ChunkEnv.equiv_getD hE' i _).trans (k24EnvGet_eq_getD env' i).symm
          have hMap : ∀ xs : List VarId, xs.map (fun i => fe'.getD i (.base (.const64 0#64))) = xs.map (k24EnvGet env') :=
            fun xs => List.map_congr_left fun i _ => hGet i
          cases blk.term with
          | br tgt argIdxs =>
            dsimp only; rw [chunkEnvOfArgsGetD_eq, hMap]
            cases hN : ChunkEnv.empty.pushList (argIdxs.map (k24EnvGet env')) <;>
              exact simKeccak24ChainLoop_eq fn hdrBid exitBid cfg fuel tgt sl' (hN ▸ ChunkEnv.equiv_ofArgs _)
          | condBr cIdx tBid tArgs fBid fArgs =>
            dsimp only
            rw [k24ValBeqFast_eq, k24ParamsMatchEnv_eq, k24ExitMatchEnv_eq, checkFinalSlotsNat_eq, hGet, hMap, hMap]
            rfl
          | _ => rfl

private theorem simKeccak24ChainFast_eq (fn : V4Fn) (hdrBid exitBid : BlockId) (cfg : KeccakLoopCfg)
    (fuel : Nat) (bid : BlockId) {fe : ChunkEnv K24Val} {env : List K24Val} (slots : List (BitVec 64 × KExpr))
    (hE : ChunkEnv.Equiv fe env) :
    simKeccak24ChainFast (idxTreeOfList fn.blocks) hdrBid exitBid cfg fuel bid fe slots =
      simKeccak24Chain fn hdrBid exitBid cfg fuel bid env slots := by
  have hEnv : ∀ bt sl, simKeccak24ChainFastEnv bt hdrBid exitBid cfg fuel bid fe sl =
      simKeccak24ChainLoop bt hdrBid exitBid cfg fuel bid fe sl := fun bt sl => by
    unfold simKeccak24ChainFastEnv; rw [forceChunkEnvD_eq]; cases fe <;> rfl
  unfold simKeccak24ChainFast
  rw [slotsToNatD_eq]
  have hMain : simKeccak24ChainLoop (idxTreeOfList fn.blocks) hdrBid exitBid cfg fuel bid fe
      (slots.map fun p => (p.1.toNat, p.2)) = simKeccak24Chain fn hdrBid exitBid cfg fuel bid env slots :=
    simKeccak24ChainLoop_eq fn hdrBid exitBid cfg fuel bid slots hE
  cases hBt : idxTreeOfList fn.blocks <;>
    (cases hSl : slots.map (fun p => (p.1.toNat, p.2)) <;>
      (dsimp only; rw [hEnv, ← hBt, ← hSl]; exact hMain))

/-- Decidable checker for a 24-round NEON `Keccak-f[1600]` loop (`loopSlotsProp` mode). -/
@[expose] def checkKeccak24 (fn : V4Fn) (bid exitBid : BlockId)
    (cfg : KeccakLoopCfg) (fuel : Nat := 8) : Bool :=
  cfg.valid &&
  simKeccak24ChainFast (idxTreeOfList fn.blocks) bid exitBid cfg fuel bid
    (ChunkEnv.ofArgs (cfg.params.map (fun p => .base p.initKVal))) (initSymSlots 0 cfg.inSlots)

/-- Decidable checker for a 24-round NEON `Keccak-f[1600]` loop on a flat stack of size `stkLen`. -/
@[expose] def checkKeccak24Flat (fn : V4Fn) (bid exitBid : BlockId) (stkLen : Nat)
    (cfg : KeccakLoopCfg) (fuel : Nat := 8) : Bool :=
  cfg.flatValid stkLen &&
  simKeccak24ChainFast (idxTreeOfList fn.blocks) bid exitBid cfg fuel bid
    (ChunkEnv.ofArgs (cfg.params.map (fun p => .base p.initKVal))) (initSymSlots 0 cfg.inSlots)

/-! ### 3.1 Shared `KExpr` / `K24Val` / `simKeccak24*` Soundness Lemmas -/

private def kXorFold (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) : List KExpr → BitVec 128
  | [] => 0#128 | x :: xs => x.eval lanes scr rcVal ^^^ kXorFold lanes scr rcVal xs

private theorem kXorFold_append (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (xs ys : List KExpr) :
    kXorFold lanes scr rcVal (xs ++ ys) = kXorFold lanes scr rcVal xs ^^^ kXorFold lanes scr rcVal ys := by
  induction xs with | nil => simp [kXorFold] | cons _ _ ih => simp [kXorFold, ih, BitVec.xor_assoc]

private theorem kXorFold_flattenXor (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (e : KExpr) :
    kXorFold lanes scr rcVal (flattenXor e) = e.eval lanes scr rcVal := by
  induction e with | xor _ _ iha ihb => simp [flattenXor, kXorFold_append, iha, ihb, KExpr.eval] | _ => simp [flattenXor, kXorFold]

private theorem kXorFold_insertSorted (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64)
    (x : KExpr) (ys : List KExpr) :
    kXorFold lanes scr rcVal (insertSorted x ys) = x.eval lanes scr rcVal ^^^ kXorFold lanes scr rcVal ys := by
  induction ys with
  | nil => simp [insertSorted, kXorFold]
  | cons y _ ih =>
    dsimp only [insertSorted]; split
    · simp only [kXorFold, ih]; rw [← BitVec.xor_assoc, BitVec.xor_comm (y.eval lanes scr rcVal), BitVec.xor_assoc]
    · simp [kXorFold]

private theorem kXorFold_sortKExprs (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (xs : List KExpr) :
    kXorFold lanes scr rcVal (sortKExprs xs) = kXorFold lanes scr rcVal xs := by
  induction xs with | nil => rfl | cons _ _ ih => simp [sortKExprs, kXorFold_insertSorted, kXorFold, ih]

private theorem kEval_rebuildXor (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64)
    (xs : List KExpr) (hne : xs ≠ []) :
    (rebuildXor xs).eval lanes scr rcVal = kXorFold lanes scr rcVal xs := by
  match xs with
  | [] => exact (hne rfl).elim
  | [_] => simp [rebuildXor, kXorFold]
  | _ :: y :: rest => simp only [rebuildXor, KExpr.eval, kXorFold]; rw [kEval_rebuildXor lanes scr rcVal (y :: rest) (by simp)]; rfl

private theorem kEval_mkXor (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (a b : KExpr) :
    (mkXor a b).eval lanes scr rcVal = a.eval lanes scr rcVal ^^^ b.eval lanes scr rcVal :=
  KeccakNeonPermute.eval_mkXor lanes scr rcVal a b

private theorem kEval_mkOr (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (a b : KExpr) :
    (mkOr a b).eval lanes scr rcVal = a.eval lanes scr rcVal ||| b.eval lanes scr rcVal := by
  unfold mkOr
  split
  · rename_i h; have heq : a = b := beq_iff_eq.mp h; subst heq; simp [BitVec.or_self]
  · rfl

private theorem kEval_mkUsra (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64) (sh : Nat) (vd vn : KExpr) :
    (mkUsra sh vd vn).eval lanes scr rcVal = simdUsra2d (vd.eval lanes scr rcVal) (vn.eval lanes scr rcVal) sh :=
  KeccakNeonPermute.eval_mkUsra lanes scr rcVal sh vd vn

private theorem bv64_sub_eq_zero_iff (a c : BitVec 64) : (a - c = 0#64) ↔ (a = c) :=
  ⟨fun hs => by have := congrArg (· + c) hs; simpa [BitVec.sub_add_cancel] using this, fun h => by subst h; simp⟩

private theorem simKeccakPure_sound_pub (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls rcBaseAddr rcOffVal rcVal : BitVec 64)
    (lanes scr : Nat → BitVec 128) (passVals : List Val)
    {op : CorePureOp} {args : List KVal} {res : KVal} (h : simKeccakPure op args = some res) :
    evalCorePureOp symAddr ab tls op (args.map (KVal.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals)) =
      res.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals := by
  cases op with
  | allocaAddr slot n =>
    dsimp only [simKeccakPure] at h; split at h; swap; · cases h
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc; rcases hc with ⟨rfl, rfl⟩; cases h; rfl
  | const w v =>
    cases w <;> simp only [simKeccakPure] at h <;> try cases h
    split at h; swap; · cases h
    rename_i hc; simp only [List.isEmpty_iff] at hc; subst hc; cases h; rfl
  | bin bop w =>
    cases bop <;> cases w <;> simp only [simKeccakPure] at h <;> try cases h
    · match args, h with
      | [.ab off, .const64 c], h' => cases h'; simp [evalCorePureOp, evalBinOp, ProofLib.V4.argAt, Val.asInt, KVal.denote, BitVec.add_assoc]
      | [.const64 c, .ab off], h' => cases h'; simp [evalCorePureOp, evalBinOp, ProofLib.V4.argAt, Val.asInt, KVal.denote, BitVec.add_comm c, BitVec.add_assoc]
      | [.rcBase, .rcOff], h' => cases h'; rfl
      | [.rcOff, .rcBase], h' => cases h'; simp [evalCorePureOp, evalBinOp, ProofLib.V4.argAt, Val.asInt, KVal.denote, BitVec.add_comm]
      | [.rcOff, .const64 c], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hc; rw [eq_of_beq hc]; cases h'; rfl
      | [.const64 c, .rcOff], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hc; rw [eq_of_beq hc]; cases h'; simp [evalCorePureOp, evalBinOp, ProofLib.V4.argAt, Val.asInt, KVal.denote, BitVec.add_comm]
    · match args, h with | [.rcOffNext, .const64 _], h' => cases h'; rfl
  | cmp p w =>
    cases p <;> cases w <;> simp only [simKeccakPure] at h <;> try cases h
    · match args, h with
      | [.subNext c, .const64 z], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'; simp [evalCorePureOp, evalCmpPred, ProofLib.V4.argAt, Val.asInt, KVal.denote, bv64_sub_eq_zero_iff]
      | [.const64 z, .subNext c], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'; simp [evalCorePureOp, evalCmpPred, ProofLib.V4.argAt, Val.asInt, KVal.denote, eq_comm (a := 0#64), bv64_sub_eq_zero_iff]
      | [.rcOffNext, .const64 c], h' => cases h'; rfl
      | [.const64 c, .rcOffNext], h' => cases h'; simp [evalCorePureOp, evalCmpPred, ProofLib.V4.argAt, Val.asInt, KVal.denote, eq_comm]
    · match args, h with
      | [.subNext c, .const64 z], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'; simp [evalCorePureOp, evalCmpPred, ProofLib.V4.argAt, Val.asInt, KVal.denote, bne, bv64_sub_eq_zero_iff]
      | [.const64 z, .subNext c], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'; simp [evalCorePureOp, evalCmpPred, ProofLib.V4.argAt, Val.asInt, KVal.denote, bne, eq_comm (a := 0#64), bv64_sub_eq_zero_iff]
      | [.rcOffNext, .const64 c], h' => cases h'; rfl
      | [.const64 c, .rcOffNext], h' => cases h'; simp [evalCorePureOp, evalCmpPred, ProofLib.V4.argAt, Val.asInt, KVal.denote, bne, eq_comm]
    · match args, h with | [.rcOffNext, .const64 _], h' => cases h'; rfl
    · match args, h with
      | [.subNext c, .const64 z], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'; rfl
  | ovf p w =>
    cases p <;> cases w <;> simp only [simKeccakPure] at h <;> try cases h
    match args, h with | [.rcOffNext, .const64 _], h' => cases h'; rfl
  | boolNot =>
    dsimp only [simKeccakPure] at h
    match args, h with
    | [.cmpEqNext c], h' => cases h'; rfl
    | [.cmpNeNext c], h' => cases h'; simp [evalCorePureOp, ProofLib.V4.argAt, KVal.denote, bne]
  | _ => cases h

private theorem mapM_base_denote (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (lanes scr : Nat → BitVec 128) (passVals : List Val) :
    ∀ {args : List K24Val} {vs : List KVal},
      args.mapM (fun | .base v => some v | .const32 _ => none) = some vs →
      args.map (K24Val.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals) =
        vs.map (KVal.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals)
  | [], vs, h => by cases h; rfl
  | .const32 _ :: _, _, h => by simp at h
  | .base v :: rest, vs, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨vs', hRest, rfl⟩
    simp [K24Val.denote, mapM_base_denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals hRest]

private theorem simKeccak24Pure_sound (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls rcBaseAddr rcOffVal rcVal : BitVec 64)
    (lanes scr : Nat → BitVec 128) (passVals : List Val)
    {op : CorePureOp} {args : List K24Val} {res : K24Val} (h : simKeccak24Pure op args = some res) :
    evalCorePureOp symAddr ab tls op (args.map (K24Val.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals)) =
      res.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals := by
  unfold simKeccak24Pure at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · split at h; swap; · cases h
    rename_i vs hMap
    cases hP : simKeccakPure op vs with
    | none => rw [hP] at h; cases h
    | some r =>
      rw [hP] at h; cases h; rw [mapM_base_denote _ _ _ _ _ _ _ hMap]
      exact simKeccakPure_sound_pub symAddr ab tls rcBaseAddr rcOffVal rcVal lanes scr passVals hP

private theorem immhb_toNat_decode_pub (immh : BitVec 4) (immb : BitVec 3) :
    (immh ++ immb).toNat = immh.toNat * 8 + immb.toNat := by
  revert immh immb; decide

private theorem immh_ne_zero_of_ge64_pub {immh : BitVec 4} {immb : BitVec 3}
    (hge : 64 ≤ (immh ++ immb).toNat) : (immh == 0#4) = false := by
  apply beq_false_of_ne; intro h; subst h
  rw [immhb_toNat_decode_pub] at hge; have := immb.isLt; simp at hge; omega

private theorem evalSimdImmShiftVal_shl2d_pub (immh : BitVec 4) (immb : BitVec 3)
    (vn : BitVec 128) (hge : 64 ≤ (immh ++ immb).toNat) :
    ProofLib.Arm64.V4.evalSimdImmShiftVal true false immh immb 10#5 0#128 vn =
      some (simdShl2d vn ((immh ++ immb).toNat - 64)) := by
  unfold ProofLib.Arm64.V4.evalSimdImmShiftVal
  have hge' : (immh ++ immb).toNat ≥ 64 := hge
  simp only [immh_ne_zero_of_ge64_pub hge, Bool.false_eq_true, ↓reduceIte, hge', Bool.not_false,
    Bool.not_true, Bool.and_false, Bool.true_and, beq_self_eq_true,
    LibsignalBinary.Proofs.Crypto.MlKem.SimdEval.mapSimdLanes_shl_2d]

private theorem evalSimdImmShiftVal_usra2d_pub (immh : BitVec 4) (immb : BitVec 3)
    (vd vn : BitVec 128) (hge : 64 ≤ (immh ++ immb).toNat) :
    ProofLib.Arm64.V4.evalSimdImmShiftVal true true immh immb 2#5 vd vn =
      some (simdUsra2d vd vn (128 - (immh ++ immb).toNat)) := by
  have hsh_le : 128 - (immh ++ immb).toNat ≤ 64 := by have := (immh ++ immb).isLt; omega
  have h1 : ProofLib.Arm64.V4.evalSimdImmShiftVal true true immh immb 2#5 vd vn =
      some (Arm64.zipSimdLanes true 64 vn vd (fun lane acc =>
        acc + Arm64.intToSimdLane 64
          (Arm64.aslRShr (Arm64.simdLaneUInt 64 lane) (128 - (immh ++ immb).toNat) false))) := by
    unfold ProofLib.Arm64.V4.evalSimdImmShiftVal
    have hge' : (immh ++ immb).toNat ≥ 64 := hge
    simp only [immh_ne_zero_of_ge64_pub hge, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      Bool.not_false, Bool.and_false, Bool.false_and, Bool.or_false,
      show (2#5 == (0b01010#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b10100#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b00000#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b01000#5 : BitVec 5)) = false by decide]
    unfold Arm64.evalSimdImmShiftNonZeroExt
    simp only [hge', ↓reduceIte, Bool.not_true, Bool.not_false, Bool.and_false, Bool.true_and,
      show (2#5 == (0b00010#5 : BitVec 5)) = true by decide,
      show (2#5 == (0b00100#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b00110#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b01110#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b10000#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b10010#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b10001#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b10011#5 : BitVec 5)) = false by decide,
      show (2#5 == (0b11111#5 : BitVec 5)) = false by decide]
    rfl
  rw [h1]; congr 1
  rw [LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux.zipSimdLanes_true_64,
    LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux.lane64_lo_mask vn,
    LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux.lane64_lo_mask vd,
    LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux.lane64_hi_mask vn,
    LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux.lane64_hi_mask vd,
    LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux.uint64_ushr_eq _ hsh_le,
    LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux.uint64_ushr_eq _ hsh_le,
    LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux.zeroExtend128_add_mask64,
    LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux.zeroExtend128_add_mask64,
    LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux.or_lo_hi_eq_pack2x64]
  apply LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux.ext_lane64 <;> simp [simdUsra2d]

private theorem arm64RawId_ofRawId_none_of_ge_pub {r : Nat} (hge : 0x100 ≤ r) :
    ProofLib.Arm64.V4.Arm64RawId.ofRawId? r = none := by
  unfold ProofLib.Arm64.V4.Arm64RawId.ofRawId?
  split <;> first | rfl | omega

private theorem arm64RawSimdEval_shl2d_pub {r : Nat} (hlo : 0x6800 ≤ r) (hhi : r < 0x7000)
    (hmod : r % 32 = 10) (vn : BitVec 128) :
    arm64RawSimdEval r [.v128 vn] = some [.v128 (simdShl2d vn ((r - 0x6800) / 32))] ∧
    ∃ eff timing retTys, arm64RawTable r = some (eff, timing, retTys) := by
  let immh : BitVec 4 := BitVec.ofNat 4 ((r - 0x6000) / 256)
  let immb : BitVec 3 := BitVec.ofNat 3 (((r - 0x6000) % 256) / 32)
  have hh_toNat : immh.toNat = (r - 0x6000) / 256 := by
    simp only [immh, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hb_toNat : immb.toNat = ((r - 0x6000) % 256) / 32 := by
    simp only [immb, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hr : r = (SimdRawKey.immShift true false immh immb 10#5).toRawId := by
    simp only [SimdRawKey.toRawId, ProofLib.Arm64.V4.boolToNat, ↓reduceIte, Bool.false_eq_true,
      hh_toNat, hb_toNat, show (10#5 : BitVec 5).toNat = 10 from rfl]; omega
  have hge : 64 ≤ (immh ++ immb).toNat := by rw [immhb_toNat_decode_pub, hh_toNat, hb_toNat]; omega
  have hsh : (immh ++ immb).toNat - 64 = (r - 0x6800) / 32 := by
    rw [immhb_toNat_decode_pub, hh_toNat, hb_toNat]; omega
  have hValid : ProofLib.Arm64.V4.simdImmShiftValid true false immh 10#5 = true := by
    simp [ProofLib.Arm64.V4.simdImmShiftValid, immh_ne_zero_of_ge64_pub hge]
  have hNoRd : ProofLib.Arm64.V4.simdImmShiftReadsRd true false 10#5 = false := by decide
  constructor
  · conv => lhs; rw [hr, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]; dsimp only
    simp only [hValid, hNoRd, ↓reduceIte, Bool.false_eq_true,
      evalSimdImmShiftVal_shl2d_pub immh immb vn hge, hsh]; rfl
  · refine ⟨.pureDet, .ditSafe, [.v128], ?_⟩
    rw [ProofLib.Arm64.V4.arm64RawTable, arm64RawId_ofRawId_none_of_ge_pub (by omega), hr,
      ProofLib.Arm64.V4.arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
    simp only [hValid, ↓reduceIte]

private theorem arm64RawSimdEval_usra2d_pub {r : Nat} (hlo : 0x7800 ≤ r) (hhi : r < 0x8000)
    (hmod : r % 32 = 2) (vd vn : BitVec 128) :
    arm64RawSimdEval r [.v128 vd, .v128 vn] = some [.v128 (simdUsra2d vd vn (64 - (r - 0x7800) / 32))] ∧
    ∃ eff timing retTys, arm64RawTable r = some (eff, timing, retTys) := by
  let immh : BitVec 4 := BitVec.ofNat 4 ((r - 0x7000) / 256)
  let immb : BitVec 3 := BitVec.ofNat 3 (((r - 0x7000) % 256) / 32)
  have hh_toNat : immh.toNat = (r - 0x7000) / 256 := by
    simp only [immh, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hb_toNat : immb.toNat = ((r - 0x7000) % 256) / 32 := by
    simp only [immb, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hr : r = (SimdRawKey.immShift true true immh immb 2#5).toRawId := by
    simp only [SimdRawKey.toRawId, ProofLib.Arm64.V4.boolToNat, ↓reduceIte,
      hh_toNat, hb_toNat, show (2#5 : BitVec 5).toNat = 2 from rfl]; omega
  have hge : 64 ≤ (immh ++ immb).toNat := by rw [immhb_toNat_decode_pub, hh_toNat, hb_toNat]; omega
  have hsh : 128 - (immh ++ immb).toNat = 64 - (r - 0x7800) / 32 := by
    rw [immhb_toNat_decode_pub, hh_toNat, hb_toNat]; omega
  have hValid : ProofLib.Arm64.V4.simdImmShiftValid true true immh 2#5 = true := by
    simp [ProofLib.Arm64.V4.simdImmShiftValid, immh_ne_zero_of_ge64_pub hge]
  have hRd : ProofLib.Arm64.V4.simdImmShiftReadsRd true true 2#5 = true := by decide
  constructor
  · conv => lhs; rw [hr, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]; dsimp only
    simp only [hValid, hRd, ↓reduceIte, evalSimdImmShiftVal_usra2d_pub immh immb vd vn hge, hsh]; rfl
  · refine ⟨.pureDet, .ditSafe, [.v128], ?_⟩
    rw [ProofLib.Arm64.V4.arm64RawTable, arm64RawId_ofRawId_none_of_ge_pub (by omega), hr,
      ProofLib.Arm64.V4.arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId]
    simp only [hValid, ↓reduceIte]

private theorem simKeccak24Raw_sound (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (lanes scr : Nat → BitVec 128) (passVals : List Val)
    {r : Nat} {args : List K24Val} {res : K24Val} (h : simKeccak24Raw r args = some res) :
    0x100 ≤ r ∧ r ≠ 0x118 ∧
    (∃ eff timing retTys, arm64RawTable r = some (eff, timing, retTys)) ∧
    arm64RawSimdEval r (args.map (K24Val.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals)) =
      some [res.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals] := by
  unfold simKeccak24Raw at h
  split at h; swap; · cases h
  rename_i vs hMap
  cases hR : simKeccakRaw r vs with
  | none => rw [hR] at h; cases h
  | some rv =>
    rw [hR] at h; cases h; rw [mapM_base_denote _ _ _ _ _ _ _ hMap]; clear hMap; dsimp only [K24Val.denote]
    unfold simKeccakRaw at hR
    split_ifs at hR with h1 h2 h3 h4 h5 h6 h7
    · rw [eq_of_beq h1]
      cases vs with
      | nil => simp at hR
      | cons v rest =>
        cases v <;> cases rest <;> try (simp at hR; done)
        cases hR
        refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
        simp only [List.map, KVal.denote]
        have hk : (SimdRawKey.simdReplicate true 3#2).toRawId = 0x137 := rfl
        rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
        change some [Val.v128 (AsmCore.mapSimdLanes true 64 0#128 fun _ => BitVec.zeroExtend 128 rcVal)] = _
        rw [ld1r_2d_pack]; rfl
    · rw [eq_of_beq h2]
      split at hR <;> cases hR
      refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
      simp only [List.map, KVal.denote, kEval_mkXor]
      have hk : (SimdRawKey.threeSame true true 0#2 3#5).toRawId = 0x383 := rfl
      rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
      have hv : ProofLib.Arm64.V4.simdThreeSameValid true true 0#2 3#5 = true := by decide
      have hr : ProofLib.Arm64.V4.simdThreeSameReadsRd true 0#2 3#5 = false := by decide
      simp only [hv, hr, ↓reduceIte, Bool.false_eq_true, evalSimdThreeSameVal]; simp
    · rw [eq_of_beq h3]
      split at hR <;> cases hR
      refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
      simp only [List.map, KVal.denote]
      have hk : (SimdRawKey.threeSame true false 1#2 3#5).toRawId = 0x323 := rfl
      rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
      have hv : ProofLib.Arm64.V4.simdThreeSameValid true false 1#2 3#5 = true := by decide
      have hr : ProofLib.Arm64.V4.simdThreeSameReadsRd false 1#2 3#5 = false := by decide
      simp only [hv, hr, ↓reduceIte, Bool.false_eq_true, evalSimdThreeSameVal]; simp [KExpr.eval]
    · rw [eq_of_beq h4]
      split at hR <;> cases hR
      refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
      simp only [List.map, KVal.denote, kEval_mkOr]
      have hk : (SimdRawKey.threeSame true false 2#2 3#5).toRawId = 0x343 := rfl
      rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
      have hv : ProofLib.Arm64.V4.simdThreeSameValid true false 2#2 3#5 = true := by decide
      have hr : ProofLib.Arm64.V4.simdThreeSameReadsRd false 2#2 3#5 = false := by decide
      simp only [hv, hr, ↓reduceIte, Bool.false_eq_true, evalSimdThreeSameVal]; simp
    · rw [eq_of_beq h5]
      split at hR <;> cases hR
      rename_i a b
      refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
      simp only [List.map, KVal.denote, KExpr.eval]
      have hk : (SimdRawKey.threeSame true false 3#2 16#5).toRawId = 0x370 := rfl
      rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
      have hv : ProofLib.Arm64.V4.simdThreeSameValid true false 3#2 16#5 = true := by decide
      have hr : ProofLib.Arm64.V4.simdThreeSameReadsRd false 3#2 16#5 = false := by decide
      simp only [hv, hr, ↓reduceIte, Bool.false_eq_true]
      have hev : evalSimdThreeSameVal true false 3#2 16#5 0#128
          (a.eval lanes scr rcVal) (b.eval lanes scr rcVal) =
          some (simdAdd2d (a.eval lanes scr rcVal) (b.eval lanes scr rcVal)) := by
        unfold evalSimdThreeSameVal
        simp only [Bool.not_true, Bool.false_eq_true, Bool.true_and, beq_self_eq_true, ↓reduceIte,
          show (3#2 : BitVec 2).toNat = 3 from rfl, show 8 <<< 3 = 64 from rfl,
          show (16#5 == (0b00011#5 : BitVec 5)) = false by decide, zipSimdLanes_add_2d]
      rw [hev]; rfl
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at h6
      rcases h6 with ⟨⟨hlo, hhi⟩, hmod⟩
      split at hR <;> cases hR
      rename_i a
      obtain ⟨hev, htbl⟩ := arm64RawSimdEval_shl2d_pub hlo hhi hmod (a.eval lanes scr rcVal)
      exact ⟨by omega, by omega, htbl, hev⟩
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at h7
      rcases h7 with ⟨⟨hlo, hhi⟩, hmod⟩
      split at hR <;> cases hR
      rename_i vd vn
      obtain ⟨hev, htbl⟩ := arm64RawSimdEval_usra2d_pub hlo hhi hmod (vd.eval lanes scr rcVal) (vn.eval lanes scr rcVal)
      refine ⟨by omega, by omega, htbl, ?_⟩; simpa [KVal.denote, kEval_mkUsra] using hev

private theorem arm64BufRaw_det_of_simdEval {r : Nat} {ins outs : List Val}
    (hGe : 0x100 ≤ r) (_hNe : r ≠ 0x118)
    (hTbl : ∃ eff timing retTys, arm64RawTable r = some (eff, timing, retTys))
    (hEv : arm64RawSimdEval r ins = some outs) :
    ∃ eff timing retTys, arm64BufRawSem.rawTable r = some (eff, timing, retTys) ∧
      ∀ outs', arm64BufRawSem.rawRel r ins outs' → outs' = outs := by
  rcases hTbl with ⟨eff, timing, retTys, hT⟩
  exact ⟨eff, timing, retTys, hT, fun _ ⟨_, hRel⟩ =>
    ProofLib.Arm64.V4.arm64RawRel_simd_eq_of_eval _ hGe hRel hEv⟩

private theorem denote_k24EnvGet (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (lanes scr : Nat → BitVec 128) (passVals : List Val) (env : List K24Val) (i : Nat) :
    envGet (env.map (K24Val.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals)) i =
      (k24EnvGet env i).denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals := by
  induction env generalizing i with | nil => rfl | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j

private theorem map_k24EnvGet_eq_envGetList (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (lanes scr : Nat → BitVec 128) (passVals : List Val) (env : List K24Val) (idxs : List Nat) :
    (idxs.map (k24EnvGet env)).map (K24Val.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals) =
      envGetList (env.map (K24Val.denote ab0 rcBaseAddr rcOffVal rcVal lanes scr passVals)) idxs := by
  induction idxs with | nil => rfl | cons _ _ ih => simp only [List.map_cons, envGetList, ih, denote_k24EnvGet]

private theorem map_denote_initK24 (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (s0 s1 : KeccakState) (scr : Nat → BitVec 128) (passVals : List Val) (ps : List KParamDesc) :
    (ps.map (fun p => K24Val.base p.initKVal)).map
        (K24Val.denote ab0 rcBaseAddr rcOffVal rcVal (dualLane s0 s1) scr passVals) =
      evalLoopParams ab0 s0 s1 rcBaseAddr rcOffVal passVals ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, ih]
    cases p <;> rfl

private theorem map_denote_nextK24 (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (s0 s1 : KeccakState) (scr : Nat → BitVec 128) (passVals : List Val) (ps : List KParamDesc)
    (hbd : ps.all (fun | .lane k => Nat.blt k 25 | _ => true) = true) :
    (ps.map (fun p => K24Val.base p.nextKVal)).map
        (K24Val.denote ab0 rcBaseAddr rcOffVal rcVal (dualLane s0 s1) scr passVals) =
      evalLoopParams ab0 (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal)
        rcBaseAddr (rcOffVal + 8#64) passVals ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hbd
    simp only [List.map_cons, ih hbd.2]
    cases p with
    | lane k =>
      simp only [KParamDesc.nextKVal, evalLoopParams, K24Val.denote, KVal.denote,
        eval_keccakSpecRound s0 s1 scr rcVal (Nat.blt_eq.mp hbd.1)]
    | _ => rfl

private theorem map_denote_exitK24 (ab0 rcBaseAddr rcOffVal rcVal : BitVec 64)
    (s0 s1 : KeccakState) (scr : Nat → BitVec 128) (passVals : List Val) (es : List KExitDesc)
    (hbd : es.all (fun | .lane k => Nat.blt k 25 | _ => true) = true) :
    (es.map (fun e => K24Val.base e.nextKVal)).map
        (K24Val.denote ab0 rcBaseAddr rcOffVal rcVal (dualLane s0 s1) scr passVals) =
      evalLoopExitArgs ab0 (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal)
        rcBaseAddr passVals es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hbd
    simp only [List.map_cons, ih hbd.2]
    cases e with
    | lane k =>
      simp only [KExitDesc.nextKVal, evalLoopExitArgs, K24Val.denote, KVal.denote,
        eval_keccakSpecRound s0 s1 scr rcVal (Nat.blt_eq.mp hbd.1)]
    | _ => rfl

/-! ### 3.2 Flat-Stack `BufReaches`, `jump`, `wpBlockTerm`, & `wpBlockPartial` Keccak-24 Soundness -/

private def SlotsDisjointIn (stkLen : Nat) (slots : List (BitVec 64 × KExpr)) : Prop :=
  (∀ p ∈ slots, p.1.toNat + 16 ≤ stkLen) ∧
  slots.Pairwise fun a b => a.1.toNat + 16 ≤ b.1.toNat ∨ b.1.toNat + 16 ≤ a.1.toNat

private def FlatSlotsMatch (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64)
    (stack : List (BitVec 8)) (slots : List (BitVec 64 × KExpr)) : Prop :=
  ∀ p ∈ slots, (stack.drop p.1.toNat).take 16 = leBytes128 (p.2.eval lanes scr rcVal)

private theorem slotPull_disjoint {stkLen : Nat} {off : BitVec 64}
    {slots rem : List (BitVec 64 × KExpr)} {e : KExpr}
    (hDisj : SlotsDisjointIn stkLen slots) (hp : slotPull off slots = some (e, rem)) :
    (off, e) ∈ slots ∧
    off.toNat + 16 ≤ stkLen ∧
    SlotsDisjointIn stkLen rem ∧
    (∀ p ∈ rem, p ∈ slots ∧ (off.toNat + 16 ≤ p.1.toNat ∨ p.1.toNat + 16 ≤ off.toNat)) := by
  induction slots generalizing rem with
  | nil => simp [slotPull] at hp
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases hDisj with ⟨hBnd, hPw⟩
    have hPw' := List.pairwise_cons.mp hPw
    unfold slotPull at hp
    split at hp
    · rename_i heq
      have hk := eq_of_beq heq; cases hp; subst hk
      exact ⟨List.Mem.head _, hBnd _ (List.Mem.head _),
        ⟨fun p hp => hBnd p (List.Mem.tail _ hp), hPw'.2⟩,
        fun p hp => ⟨List.Mem.tail _ hp, hPw'.1 p hp⟩⟩
    · cases htl : slotPull off tl with
      | none => rw [htl] at hp; cases hp
      | some p =>
        rcases p with ⟨e', rem'⟩
        simp only [htl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        obtain ⟨hMem, hOffBnd, ⟨hRemBnd, hRemPw⟩, hRemSub⟩ :=
          ih ⟨fun q hq => hBnd q (List.Mem.tail _ hq), hPw'.2⟩ htl
        refine ⟨List.Mem.tail _ hMem, hOffBnd, ⟨?_, List.pairwise_cons.mpr ⟨?_, hRemPw⟩⟩, ?_⟩
        · intro q hq; cases hq with
          | head => exact hBnd _ (List.Mem.head _)
          | tail _ hqt => exact hRemBnd q hqt
        · intro q hq; exact hPw'.1 q (hRemSub q hq).1
        · intro q hq; cases hq with
          | head =>
            have hK := hPw'.1 (off, e') hMem
            exact ⟨List.Mem.head _, hK.symm⟩
          | tail _ hqt =>
            have hR := hRemSub q hqt
            exact ⟨List.Mem.tail _ hR.1, hR.2⟩

private theorem bufFuncMReaches_simKeccak24Ops
    {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rcBaseAddr : BitVec 64} {dqRc : Dfrac} {r stkLen stkIdx rcIdx : Nat}
    (hr : r < 24) (hNeIdx : stkIdx ≠ rcIdx) (hStkLen64 : stkLen ≤ 2 ^ 64)
    {lanes scr : Nat → BitVec 128} {passVals : List Val}
    {origOffs : List Nat}
    {ops : List Op} {env env' : List K24Val} {slots slots' : List (BitVec 64 × KExpr)}
    {stack : List (BitVec 8)} {rs : RegEnv} {m : BufMem}
    {α : Type} {k : List Val → RegEnv → ProofLib.Core.V5.FuncM α} {Q : α → BufMem → Prop}
    (hSim : simKeccak24Ops ops env slots = some (env', slots'))
    (hStkLen : stack.length = stkLen)
    (hDisj : SlotsDisjointIn stkLen slots)
    (hSub : ∀ p ∈ slots, p.1.toNat ∈ origOffs)
    (hMatch : FlatSlotsMatch lanes scr (keccakRoundConstants.getD r 0#64) stack slots)
    (hStkAt : m[stkIdx]? = some (.init (ab 0) .full stack))
    (hRcAt : m[rcIdx]? = some (.init rcBaseAddr dqRc keccakRcAtom.bytes))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = stkLen →
      SlotsDisjointIn stkLen slots' →
      (∀ p ∈ slots', p.1.toNat ∈ origOffs) →
      FlatSlotsMatch lanes scr (keccakRoundConstants.getD r 0#64) stack' slots' →
      (∀ i, (∀ o ∈ origOffs, i < o ∨ o + 16 ≤ i) → stack'[i]? = stack[i]?) →
      BufFuncMReaches (m.set stkIdx (.init (ab 0) .full stack'))
        (k (env'.map (K24Val.denote (ab 0) rcBaseAddr (BitVec.ofNat 64 (8 * r))
          (keccakRoundConstants.getD r 0#64) lanes scr passVals)) rs) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.map .orig)
      (env.map (K24Val.denote (ab 0) rcBaseAddr (BitVec.ofNat 64 (8 * r))
        (keccakRoundConstants.getD r 0#64) lanes scr passVals)) rs k) Q arm64BufRawSem := by
  induction ops generalizing env slots stack m with
  | nil =>
    simp only [simKeccak24Ops, Option.some.injEq, Prod.mk.injEq] at hSim; rcases hSim with ⟨rfl, rfl⟩
    rw [← list_set_eq_self hStkAt]
    exact hCont stack hStkLen hDisj hSub hMatch (fun _ _ => rfl)
  | cons op rest ih =>
    let rcOff := BitVec.ofNat 64 (8 * r)
    let rcVal := keccakRoundConstants.getD r 0#64
    match op, hSim with
    | .pure pOp argIdxs, hSim =>
      dsimp only [simKeccak24Ops] at hSim; split at hSim <;> try cases hSim
      rename_i v hp
      have hev := simKeccak24Pure_sound symAddr ab tls rcBaseAddr rcOff rcVal lanes scr passVals hp
      rw [map_k24EnvGet_eq_envGetList] at hev
      dsimp only [List.map, evalPromotedOps]; rw [hev]
      exact ih hSim hStkLen hDisj hSub hMatch hStkAt hRcAt hCont
    | .isaRaw rid argIdxs, hSim =>
      dsimp only [simKeccak24Ops] at hSim; split at hSim <;> try cases hSim
      rename_i v hraw
      obtain ⟨hge, hne, htbl, hev⟩ := simKeccak24Raw_sound (ab 0) rcBaseAddr rcOff rcVal lanes scr passVals hraw
      rw [map_k24EnvGet_eq_envGetList] at hev
      obtain ⟨eff, timing, retTys, hT, hDet⟩ := arm64BufRaw_det_of_simdEval hge hne htbl hev
      dsimp only [List.map, evalPromotedOps]
      exact BufFuncMReaches.isaRaw_det1 hT hDet (ih hSim hStkLen hDisj hSub hMatch hStkAt hRcAt hCont)
    | .load .w64 addrIdx, hSim =>
      dsimp only [simKeccak24Ops] at hSim; split at hSim <;> try cases hSim
      rename_i ha
      have hRcLen : keccakRcAtom.bytes.length = 192 :=
        LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata.keccakRcAtom_bytes_len
      have hAddrEq : (envGet (env.map (K24Val.denote (ab 0) rcBaseAddr rcOff rcVal lanes scr passVals)) addrIdx).as64 =
          rcBaseAddr + BitVec.ofNat 64 (8 * r) := by
        rw [denote_k24EnvGet, ha]; rfl
      have hRd := BufCell.read_init_at rcBaseAddr dqRc keccakRcAtom.bytes (8 * r) .w64
        (by rw [hRcLen]; decide) (by simp [MemW.bytes, hRcLen]; omega)
      rw [← hAddrEq, show MemW.w64.bytes = 8 from rfl, keccakRcAtom_slice_eq_leBytes64 hr,
        ProofLib.V4.Tactics.val_decodeLE_w64] at hRd
      dsimp only [List.map, evalPromotedOps]
      exact BufFuncMReaches.load_at hRcAt hRd (ih hSim hStkLen hDisj hSub hMatch hStkAt hRcAt hCont)
    | .load .w128 addrIdx, hSim =>
      dsimp only [simKeccak24Ops] at hSim; split at hSim <;> try cases hSim
      rename_i off ha; split at hSim <;> try cases hSim
      rename_i e rem hp
      obtain ⟨hMem, hOffBnd, _, _⟩ := slotPull_disjoint hDisj hp
      have hAddrEq : (envGet (env.map (K24Val.denote (ab 0) rcBaseAddr rcOff rcVal lanes scr passVals)) addrIdx).as64 =
          ab 0 + BitVec.ofNat 64 off.toNat := by
        rw [denote_k24EnvGet, ha]; simp [K24Val.denote, KVal.denote, Val.as64]
      have hRd := BufCell.read_init_at (ab 0) .full stack off.toNat .w128 (by omega) (by simp [MemW.bytes]; omega)
      rw [← hAddrEq, show MemW.w128.bytes = 16 from rfl, hMatch (off, e) hMem,
        ProofLib.V4.Tactics.val_decodeLE_w128] at hRd
      dsimp only [List.map, evalPromotedOps]
      exact BufFuncMReaches.load_at hStkAt hRd (ih hSim hStkLen hDisj hSub hMatch hStkAt hRcAt hCont)
    | .store .w128 addrIdx valIdx, hSim =>
      dsimp only [simKeccak24Ops] at hSim; split at hSim <;> try cases hSim
      rename_i off eNew ha hv; split at hSim <;> try cases hSim
      rename_i eOld rem hp
      obtain ⟨hMem, hOffBnd, ⟨hRemBnd, hRemPw⟩, hRemSub⟩ := slotPull_disjoint hDisj hp
      have hAddrEq : (envGet (env.map (K24Val.denote (ab 0) rcBaseAddr rcOff rcVal lanes scr passVals)) addrIdx).as64 =
          ab 0 + BitVec.ofNat 64 off.toNat := by
        rw [denote_k24EnvGet, ha]; simp [K24Val.denote, KVal.denote, Val.as64]
      have hValEq : envGet (env.map (K24Val.denote (ab 0) rcBaseAddr rcOff rcVal lanes scr passVals)) valIdx =
          .v128 (eNew.eval lanes scr rcVal) := by rw [denote_k24EnvGet, hv]; rfl
      have hWr := BufCell.write_init_at (ab 0) stack off.toNat .w128
        (envGet (env.map (K24Val.denote (ab 0) rcBaseAddr rcOff rcVal lanes scr passVals)) valIdx)
        (by omega) (by simp [MemW.bytes]; omega)
      rw [← hAddrEq] at hWr
      have hStkLt : stkIdx < m.length := (List.getElem?_eq_some_iff.mp hStkAt).1
      dsimp only [List.map, evalPromotedOps]
      refine BufFuncMReaches.store_at hStkAt hWr ?_
      rw [bufMem_replaceAt_singleton hStkLt, hValEq, ProofLib.V4.Tactics.val_encodeLE_w128]
      set bs16 := leBytes128 (eNew.eval lanes scr rcVal)
      set stack1 := updateBytes stack off.toNat bs16
      have hBs16Len : bs16.length = 16 := AtomSep.Pure.leBytes128_length _
      have hLen1 : stack1.length = stkLen := by rw [updateBytes_len (by rw [hBs16Len]; omega), hStkLen]
      have hDisj1 : SlotsDisjointIn stkLen ((off, eNew) :: rem) :=
        ⟨fun q hq => by cases hq with | head => exact hOffBnd | tail _ hqt => exact hRemBnd q hqt,
         List.pairwise_cons.mpr ⟨fun q hq => (hRemSub q hq).2, hRemPw⟩⟩
      have hSub1 : ∀ q ∈ (off, eNew) :: rem, q.1.toNat ∈ origOffs := fun q hq => by
        cases hq with | head => exact hSub (off, eOld) hMem | tail _ hqt => exact hSub q (hRemSub q hqt).1
      have hMatch1 : FlatSlotsMatch lanes scr rcVal stack1 ((off, eNew) :: rem) := fun q hq => by
        cases hq with
        | head => simpa [stack1, hBs16Len] using updateBytes_drop_take_self (bs := stack) (xs := bs16) (off := off.toNat) (by rw [hBs16Len]; omega)
        | tail _ hqt =>
          have hD := (hRemSub q hqt).2
          rw [updateBytes_drop_take_disjoint (by rw [hBs16Len]; omega) (by rw [hBs16Len]; omega)]
          exact hMatch q (hRemSub q hqt).1
      have hStkAt1 : (m.set stkIdx (.init (ab 0) .full stack1))[stkIdx]? = some (.init (ab 0) .full stack1) :=
        List.getElem?_set_self hStkLt
      have hRcAt1 : (m.set stkIdx (.init (ab 0) .full stack1))[rcIdx]? = some (.init rcBaseAddr dqRc keccakRcAtom.bytes) := by
        rw [List.getElem?_set_ne hNeIdx, hRcAt]
      refine ih hSim hLen1 hDisj1 hSub1 hMatch1 hStkAt1 hRcAt1 fun stack' hL' hD' hS' hM' hPres' => ?_
      rw [List.set_set]
      exact hCont stack' hL' hD' hS' hM' fun i hi => by
        rw [hPres' i hi]
        have hOut := hi off.toNat (hSub (off, eOld) hMem)
        exact updateBytes_getElem?_outside (by rw [hBs16Len]; omega) (by rw [hBs16Len]; omega)

private theorem bufReaches_simKeccak24Chain
    {fn : V4Fn} {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {hdrBid exitBid : BlockId} {kcfg : KeccakLoopCfg}
    (hbdP : kcfg.params.all (fun | .lane k => Nat.blt k 25 | _ => true) = true)
    (hbdOut : kcfg.outSlots.all (fun | (_, some k) => Nat.blt k 25 | _ => true) = true)
    (hbdE : kcfg.exitArgs.all (fun | .lane k => Nat.blt k 25 | _ => true) = true)
    {rcBaseAddr : BitVec 64} {dqRc : Dfrac} {r stkLen stkIdx rcIdx : Nat}
    (hr : r < 24) (hNeIdx : stkIdx ≠ rcIdx) (hStkLen64 : stkLen ≤ 2 ^ 64)
    {s0 s1 : KeccakState} {scr : Nat → BitVec 128} {passVals : List Val} {rs : RegEnv} :
    ∀ (fuel : Nat) (bid : BlockId) (sargs : List K24Val) (slots : List (BitVec 64 × KExpr))
      (stack : List (BitVec 8)) (m : BufMem),
      simKeccak24Chain fn hdrBid exitBid kcfg fuel bid sargs.reverse slots = true →
      stack.length = stkLen →
      SlotsDisjointIn stkLen slots →
      (∀ p ∈ slots, p.1.toNat ∈ kcfg.slots.map Prod.fst) →
      FlatSlotsMatch (dualLane s0 s1) scr (keccakRoundConstants.getD r 0#64) stack slots →
      m[stkIdx]? = some (.init (ab 0) .full stack) →
      m[rcIdx]? = some (.init rcBaseAddr dqRc keccakRcAtom.bytes) →
      (∀ stack' : List (BitVec 8),
        stack'.length = stkLen →
        (∀ p ∈ kcfg.outSlots, ∀ k, p.2 = some k →
          (stack'.drop p.1.toNat).take 16 =
            leBytes128 (dualLane (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
              (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64)) k)) →
        (∀ i, (∀ o ∈ kcfg.slots.map Prod.fst, i < o ∨ o + 16 ≤ i) → stack'[i]? = stack[i]?) →
        let rcVal := keccakRoundConstants.getD r 0#64
        if (BitVec.ofNat 64 (8 * r) + 8#64) != 0xc0#64 then
          BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop hdrBid
            (evalLoopParams (ab 0) (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal)
              rcBaseAddr (BitVec.ofNat 64 (8 * r) + 8#64) passVals kcfg.params)
            rs (m.set stkIdx (.init (ab 0) .full stack')) arm64BufRawSem
        else
          BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop exitBid
            (evalLoopExitArgs (ab 0) (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal)
              rcBaseAddr passVals kcfg.exitArgs)
            rs (m.set stkIdx (.init (ab 0) .full stack')) arm64BufRawSem) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bid
        (sargs.map (K24Val.denote (ab 0) rcBaseAddr (BitVec.ofNat 64 (8 * r))
          (keccakRoundConstants.getD r 0#64) (dualLane s0 s1) scr passVals))
        rs m arm64BufRawSem
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _ => by simp [simKeccak24Chain] at hchk
  | fuel + 1, bid, sargs, slots, stack, m, hchk, hStkLen, hDisj, hSub, hMatch, hStkAt, hRcAt, hCont => by
    simp only [simKeccak24Chain] at hchk
    cases hblk : fn.blocks[bid]? with
    | none => simp [hblk] at hchk
    | some blk =>
      simp only [hblk] at hchk
      cases hsim : simKeccak24Ops blk.ops sargs.reverse slots with
      | none => simp [hsim] at hchk
      | some st =>
        rcases st with ⟨env', slots'⟩; simp only [hsim] at hchk
        have hOps := promoteBlock_ops_empty_eq bid blk
        have hStkLt : stkIdx < m.length := (List.getElem?_eq_some_iff.mp hStkAt).1
        set rcOff := BitVec.ofNat 64 (8 * r)
        set rcVal := keccakRoundConstants.getD r 0#64
        cases hterm : blk.term with
        | br tgt argIdxs =>
          simp only [hterm] at hchk
          refine BufReaches.stepMid _ _ _ _
            (fun out m' => ∃ stack1 : List (BitVec 8),
              stack1.length = stkLen ∧ SlotsDisjointIn stkLen slots' ∧
              (∀ p ∈ slots', p.1.toNat ∈ kcfg.slots.map Prod.fst) ∧
              FlatSlotsMatch (dualLane s0 s1) scr rcVal stack1 slots' ∧
              (∀ i, (∀ o ∈ kcfg.slots.map Prod.fst, i < o ∨ o + 16 ≤ i) → stack1[i]? = stack[i]?) ∧
              out = .jump tgt ((argIdxs.map (k24EnvGet env')).map
                (K24Val.denote (ab 0) rcBaseAddr rcOff rcVal (dualLane s0 s1) scr passVals)) rs ∧
              m' = m.set stkIdx (.init (ab 0) .full stack1))
            ?_ (fun _ _ _ ⟨_, _, _, _, _, _, hOut, _⟩ => by cases hOut) ?_
          · rw [evalPromotedBlockStep_of_eq fn Mem2RegPlan.empty symAddr ab tls bid hblk, hOps, ← List.map_reverse]
            refine bufFuncMReaches_simKeccak24Ops hr hNeIdx hStkLen64 hsim hStkLen hDisj hSub hMatch hStkAt hRcAt
              fun stack1 hL1 hD1 hS1 hM1 hP1 => ?_
            rw [hterm]; dsimp only [evalPromotedTerm]
            rw [← map_k24EnvGet_eq_envGetList]
            exact BufFuncMReaches.ret ⟨stack1, hL1, hD1, hS1, hM1, hP1, rfl, rfl⟩
          · rintro nb nvs nrs m' ⟨stack1, hL1, hD1, hS1, hM1, hP1, hOut, rfl⟩; cases hOut
            refine bufReaches_simKeccak24Chain hbdP hbdOut hbdE hr hNeIdx hStkLen64 fuel tgt
              (argIdxs.map (k24EnvGet env')) slots' stack1 (m.set stkIdx (.init (ab 0) .full stack1))
              hchk hL1 hD1 hS1 hM1 (List.getElem?_set_self hStkLt)
              (by rw [List.getElem?_set_ne hNeIdx, hRcAt]) fun stack' hL' hOut' hP' => ?_
            have hCont' := hCont stack' hL' hOut' (fun i hi => by rw [hP' i hi, hP1 i hi])
            rw [List.set_set]; exact hCont'
        | condBr cIdx tBid tArgs fBid fArgs =>
          simp only [hterm, Bool.and_eq_true, beq_iff_eq] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨hTBid, hFBid⟩, hc⟩, htargs⟩, hfargs⟩, hfinalSlots⟩
          have hExtractOut : ∀ (specSlots : List (BitVec 64 × Option Nat)) (cur : List (BitVec 64 × KExpr))
              (stack1 : List (BitVec 8)),
              specSlots.all (fun | (_, some k) => Nat.blt k 25 | _ => true) = true →
              checkFinalSlots specSlots cur = true →
              SlotsDisjointIn stkLen cur →
              FlatSlotsMatch (dualLane s0 s1) scr rcVal stack1 cur →
              ∀ p ∈ specSlots, ∀ k, p.2 = some k →
                (stack1.drop p.1.toNat).take 16 =
                  leBytes128 (dualLane (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal) k) := by
            intro specSlots
            induction specSlots with
            | nil => intro _ _ _ _ _ _ _ hp; cases hp
            | cons hd tl ihS =>
              intro cur stack1 hbdS hfc hD1 hM1 p hp k hk
              rcases hd with ⟨off, optL⟩
              simp only [List.all_cons, Bool.and_eq_true] at hbdS
              unfold checkFinalSlots at hfc
              cases hpull : slotPull off cur with
              | none => rw [hpull] at hfc; cases hfc
              | some pr =>
                rcases pr with ⟨e, rem⟩; rw [hpull] at hfc; simp only [Bool.and_eq_true] at hfc
                obtain ⟨hMem, _, hRemD, hRemSub⟩ := slotPull_disjoint hD1 hpull
                cases hp with
                | head =>
                  subst hk
                  have heq : e = keccakSpecRound k := eq_of_beq hfc.1
                  have hMk := hM1 (off, e) hMem
                  rw [heq, eval_keccakSpecRound s0 s1 scr rcVal (Nat.blt_eq.mp hbdS.1)] at hMk
                  exact hMk
                | tail _ hpt =>
                  exact ihS rem stack1 hbdS.2 hfc.2 hRemD (fun q hq => hM1 q (hRemSub q hq).1) p hpt k hk
          refine BufReaches.stepMid _ _ _ _
            (fun out m' => ∃ stack1 : List (BitVec 8),
              stack1.length = stkLen ∧
              (∀ p ∈ kcfg.outSlots, ∀ k, p.2 = some k →
                (stack1.drop p.1.toNat).take 16 =
                  leBytes128 (dualLane (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal) k)) ∧
              (∀ i, (∀ o ∈ kcfg.slots.map Prod.fst, i < o ∨ o + 16 ≤ i) → stack1[i]? = stack[i]?) ∧
              out = (if (rcOff + 8#64) != 0xc0#64 then
                .jump hdrBid (evalLoopParams (ab 0) (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal)
                  rcBaseAddr (rcOff + 8#64) passVals kcfg.params) rs
              else
                .jump exitBid (evalLoopExitArgs (ab 0) (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal)
                  rcBaseAddr passVals kcfg.exitArgs) rs) ∧
              m' = m.set stkIdx (.init (ab 0) .full stack1))
            ?_ (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by split at hOut <;> cases hOut) ?_
          · rw [evalPromotedBlockStep_of_eq fn Mem2RegPlan.empty symAddr ab tls bid hblk, hOps, ← List.map_reverse]
            refine bufFuncMReaches_simKeccak24Ops hr hNeIdx hStkLen64 hsim hStkLen hDisj hSub hMatch hStkAt hRcAt
              fun stack1 hL1 hD1 _ hM1 hP1 => ?_
            rw [hterm]; dsimp only [evalPromotedTerm]
            rw [denote_k24EnvGet, hc]; dsimp only [K24Val.denote, KVal.denote, Val.asBool]
            have hOutOk := hExtractOut kcfg.outSlots slots' stack1 hbdOut hfinalSlots hD1 hM1
            by_cases hne : ((BitVec.ofNat 64 (8 * r) + 8#64) != 0xc0#64) = true
            · simp only [hne, ↓reduceIte]
              rw [hTBid, ← map_k24EnvGet_eq_envGetList, htargs, map_denote_nextK24 _ _ _ _ _ _ _ _ _ hbdP]
              exact BufFuncMReaches.ret ⟨stack1, hL1, hOutOk, hP1, by simp [rcOff, rcVal, hne], rfl⟩
            · simp only [Bool.eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte]
              rw [hFBid, ← map_k24EnvGet_eq_envGetList, hfargs, map_denote_exitK24 _ _ _ _ _ _ _ _ _ hbdE]
              exact BufFuncMReaches.ret ⟨stack1, hL1, hOutOk, hP1, by simp [rcOff, rcVal, Bool.eq_false_iff.mpr hne], rfl⟩
          · rintro nb nvs nrs m' ⟨stack1, hL1, hOutOk, hP1, hOut, rfl⟩
            have hC := hCont stack1 hL1 hOutOk hP1
            by_cases hne : ((rcOff + 8#64) != 0xc0#64) = true
            · simp only [hne, ↓reduceIte] at hOut hC; cases hOut; exact hC
            · simp only [Bool.eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte] at hOut hC; cases hOut; exact hC
        | _ => simp [hterm] at hchk

private theorem initSymSlots_disjoint_and_sub {stkLen : Nat} (hStk64 : stkLen ≤ 2 ^ 64)
    (slots : List (Nat × Option Nat × Option Nat))
    (hD : KeccakLoopCfg.slotsDisjointIn stkLen (slots.map Prod.fst) = true) :
    ∀ nextId,
      SlotsDisjointIn stkLen (initSymSlots nextId (slots.map fun (o, inL, _) => (BitVec.ofNat 64 o, inL))) ∧
      (∀ p ∈ initSymSlots nextId (slots.map fun (o, inL, _) => (BitVec.ofNat 64 o, inL)),
        p.1.toNat ∈ slots.map Prod.fst) := by
  induction slots with
  | nil => intro _; exact ⟨⟨(fun _ h => by cases h), List.Pairwise.nil⟩, (fun _ h => by cases h)⟩
  | cons hd tl ih =>
    rcases hd with ⟨o, inL, outL⟩
    simp only [List.map_cons, KeccakLoopCfg.slotsDisjointIn, natDisjointAll_eq, Bool.and_eq_true, Nat.ble_eq,
      List.all_eq_true, Bool.or_eq_true] at hD
    rcases hD with ⟨⟨hoBnd, hoDisj⟩, hTlD⟩
    have hoToNat : (BitVec.ofNat 64 o).toNat = o := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega) hStk64)]
    intro nextId
    have hNext := ih hTlD (match inL with | some _ => nextId | none => nextId + 1)
    have hSubAll : ∀ (k : Nat) (p : BitVec 64 × KExpr),
        p ∈ initSymSlots k (tl.map fun (o', inL', _) => (BitVec.ofNat 64 o', inL')) →
        p.1.toNat ∈ tl.map Prod.fst := fun k p hp => (ih hTlD k).2 p hp
    cases inL with
    | some lane =>
      rcases hNext with ⟨⟨hTlB, hTlP⟩, hTlSub⟩
      refine ⟨⟨fun p hp => by cases hp with | head => rw [hoToNat]; exact hoBnd | tail _ ht => exact hTlB p ht,
        List.pairwise_cons.mpr ⟨fun p hp => by rw [hoToNat]; exact hoDisj p.1.toNat (hTlSub p hp), hTlP⟩⟩,
        fun p hp => by cases hp with | head => rw [hoToNat]; exact List.Mem.head _ | tail _ ht => exact List.Mem.tail _ (hTlSub p ht)⟩
    | none =>
      rcases hNext with ⟨⟨hTlB, hTlP⟩, hTlSub⟩
      refine ⟨⟨fun p hp => by cases hp with | head => rw [hoToNat]; exact hoBnd | tail _ ht => exact hTlB p ht,
        List.pairwise_cons.mpr ⟨fun p hp => by rw [hoToNat]; exact hoDisj p.1.toNat (hTlSub p hp), hTlP⟩⟩,
        fun p hp => by cases hp with | head => rw [hoToNat]; exact List.Mem.head _ | tail _ ht => exact List.Mem.tail _ (hTlSub p ht)⟩

private theorem exists_scr_initSymSlots {s0 s1 : KeccakState} {rcVal : BitVec 64}
    {stack : List (BitVec 8)} (_hStk64 : stack.length ≤ 2 ^ 64) :
    ∀ (specSlots : List (BitVec 64 × Option Nat)) (nextId : Nat),
      (∀ p ∈ specSlots, p.1.toNat + 16 ≤ stack.length) →
      (∀ p ∈ specSlots, ∀ k, p.2 = some k → (stack.drop p.1.toNat).take 16 = leBytes128 (dualLane s0 s1 k)) →
      ∃ scr : Nat → BitVec 128,
        FlatSlotsMatch (dualLane s0 s1) scr rcVal stack (initSymSlots nextId specSlots) := by
  intro specSlots
  induction specSlots with
  | nil => intro _ _ _; exact ⟨fun _ => 0#128, fun _ h => by cases h⟩
  | cons hd tl ih =>
    rcases hd with ⟨off, optL⟩
    intro nextId hBnd hIn
    cases optL with
    | some k =>
      obtain ⟨scr, hScr⟩ := ih nextId (fun p hp => hBnd p (List.Mem.tail _ hp))
        (fun p hp => hIn p (List.Mem.tail _ hp))
      refine ⟨scr, fun p hp => ?_⟩
      cases hp with
      | head => exact hIn _ (List.Mem.head _) k rfl
      | tail _ ht => exact hScr p ht
    | none =>
      obtain ⟨scr, hScr⟩ := ih (nextId + 1) (fun p hp => hBnd p (List.Mem.tail _ hp))
        (fun p hp => hIn p (List.Mem.tail _ hp))
      have hFresh : ∀ (k : Nat) (l : List (BitVec 64 × Option Nat)) (p : BitVec 64 × KExpr),
          p ∈ initSymSlots k l →
          ∀ scr1 scr2, (∀ id, k ≤ id → scr1 id = scr2 id) →
            p.2.eval (dualLane s0 s1) scr1 rcVal = p.2.eval (dualLane s0 s1) scr2 rcVal := by
        intro k l
        induction l generalizing k with
        | nil => intro _ h; cases h
        | cons x xs ihL =>
          intro p hp scr1 scr2 hEq
          rcases x with ⟨ox, optX⟩
          cases optX with
          | some _ =>
            cases hp with
            | head => rfl
            | tail _ ht => exact ihL k p ht scr1 scr2 hEq
          | none =>
            cases hp with
            | head => exact hEq k (Nat.le_refl k)
            | tail _ ht => exact ihL (k + 1) p ht scr1 scr2 (fun id hid => hEq id (by omega))
      let scr' : Nat → BitVec 128 := fun id => if id = nextId then word128OfBytesLE stack off.toNat else scr id
      refine ⟨scr', fun p hp => ?_⟩
      cases hp with
      | head =>
        have h16 := hBnd _ (List.Mem.head _)
        simp only [KExpr.eval, scr', ↓reduceIte]
        exact (AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)).symm
      | tail _ ht =>
        have hEq := hFresh (nextId + 1) tl p ht scr' scr (fun id hid => by simp [scr', show id ≠ nextId by omega])
        rw [hEq]; exact hScr p ht

/-- Flat-stack `BufReaches` 24-round `Keccak-f[1600]` loop theorem from `checkKeccak24Flat`. -/
theorem bufReaches_keccak24_of_check
    {fn : V4Fn} {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {bid exitBid : BlockId} {stkLen fuel : Nat}
    (kcfg : KeccakLoopCfg)
    (hchk : checkKeccak24Flat fn bid exitBid stkLen kcfg fuel = true)
    {rcBaseAddr : BitVec 64} {dqRc : Dfrac} {stkIdx rcIdx : Nat}
    (hNeIdx : stkIdx ≠ rcIdx) (hStkLen64 : stkLen ≤ 2 ^ 64)
    {s0 s1 : KeccakState} {passVals : List Val} {stack : List (BitVec 8)} {rs : RegEnv} {m : BufMem}
    (hStkLen : stack.length = stkLen)
    (hInSlots : ∀ p ∈ kcfg.inSlots, ∀ k, p.2 = some k →
      (stack.drop p.1.toNat).take 16 = leBytes128 (dualLane s0 s1 k))
    (hStkAt : m[stkIdx]? = some (.init (ab 0) .full stack))
    (hRcAt : m[rcIdx]? = some (.init rcBaseAddr dqRc keccakRcAtom.bytes))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = stkLen →
      (∀ p ∈ kcfg.outSlots, ∀ k, p.2 = some k →
        (stack'.drop p.1.toNat).take 16 = leBytes128 (dualLane (keccakF1600 s0) (keccakF1600 s1) k)) →
      (∀ i, (∀ o ∈ kcfg.slots.map Prod.fst, i < o ∨ o + 16 ≤ i) → stack'[i]? = stack[i]?) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop exitBid
        (evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1) rcBaseAddr passVals kcfg.exitArgs)
        rs (m.set stkIdx (.init (ab 0) .full stack')) arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bid
      (evalLoopParams (ab 0) s0 s1 rcBaseAddr 0#64 passVals kcfg.params)
      rs m arm64BufRawSem := by
  simp only [checkKeccak24Flat, KeccakLoopCfg.flatValid, KeccakLoopCfg.valid, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hbdP, hbdE⟩, hSlotsOk⟩, hFlatD⟩, hchain⟩
  rw [simKeccak24ChainFast_eq fn bid exitBid kcfg fuel bid _ (ChunkEnv.equiv_ofArgs _)] at hchain
  have hbdOut : kcfg.outSlots.all (fun | (_, some k) => Nat.blt k 25 | _ => true) = true := by
    rw [KeccakLoopCfg.outSlots, List.all_map, List.all_eq_true]
    intro p hp; rcases p with ⟨o, inL, outL⟩
    have h1 := List.all_eq_true.mp hSlotsOk (o, inL, outL) hp; simp only [Bool.and_eq_true] at h1
    cases outL <;> exact h1.2
  obtain ⟨hInitDisj, hInitSub⟩ := initSymSlots_disjoint_and_sub hStkLen64 kcfg.slots hFlatD 0
  have hInBnd : ∀ p ∈ kcfg.inSlots, p.1.toNat + 16 ≤ stkLen := by
    intro p hp
    rw [KeccakLoopCfg.inSlots, List.mem_map] at hp
    rcases hp with ⟨⟨o, inL, outL⟩, hMem, rfl⟩
    have hD1 : ∀ (l : List Nat), KeccakLoopCfg.slotsDisjointIn stkLen l = true → ∀ x ∈ l, x + 16 ≤ stkLen := by
      intro l; induction l with
      | nil => intro _ _ h; cases h
      | cons a tl ih =>
        intro hd x hx; simp only [KeccakLoopCfg.slotsDisjointIn, Bool.and_eq_true, Nat.ble_eq] at hd
        cases hx with | head => exact hd.1.1 | tail _ ht => exact ih hd.2 x ht
    have hoB := hD1 _ hFlatD o (List.mem_map.mpr ⟨(o, inL, outL), hMem, rfl⟩)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega) hStkLen64)]
    exact hoB
  have hOutToIn : ∀ (st0 st1 : KeccakState) (stk : List (BitVec 8)),
      (∀ p ∈ kcfg.outSlots, ∀ k, p.2 = some k → (stk.drop p.1.toNat).take 16 = leBytes128 (dualLane st0 st1 k)) →
      (∀ p ∈ kcfg.inSlots, ∀ k, p.2 = some k → (stk.drop p.1.toNat).take 16 = leBytes128 (dualLane st0 st1 k)) := by
    intro st0 st1 stk hOut p hp k hk
    rw [KeccakLoopCfg.inSlots, List.mem_map] at hp
    rcases hp with ⟨⟨o, inL, outL⟩, hMem, rfl⟩
    dsimp only at hk; subst hk
    have hV := List.all_eq_true.mp hSlotsOk (o, some k, outL) hMem
    simp only [Bool.and_eq_true, beq_iff_eq] at hV
    exact hOut (BitVec.ofNat 64 o, outL) (List.mem_map.mpr ⟨(o, some k, outL), hMem, rfl⟩) k hV.1.2
  have hStkLt : stkIdx < m.length := (List.getElem?_eq_some_iff.mp hStkAt).1
  have hInd : ∀ (rem r : Nat) (st0 st1 : KeccakState) (stk : List (BitVec 8)) (mCur : BufMem),
      r + rem = 24 → 0 < rem →
      keccakRoundFrom r st0 = keccakF1600 s0 → keccakRoundFrom r st1 = keccakF1600 s1 →
      stk.length = stkLen →
      (∀ p ∈ kcfg.inSlots, ∀ k, p.2 = some k → (stk.drop p.1.toNat).take 16 = leBytes128 (dualLane st0 st1 k)) →
      mCur[stkIdx]? = some (.init (ab 0) .full stk) →
      mCur[rcIdx]? = some (.init rcBaseAddr dqRc keccakRcAtom.bytes) →
      (∀ stack' : List (BitVec 8),
        stack'.length = stkLen →
        (∀ p ∈ kcfg.outSlots, ∀ k, p.2 = some k →
          (stack'.drop p.1.toNat).take 16 = leBytes128 (dualLane (keccakF1600 s0) (keccakF1600 s1) k)) →
        (∀ i, (∀ o ∈ kcfg.slots.map Prod.fst, i < o ∨ o + 16 ≤ i) → stack'[i]? = stk[i]?) →
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop exitBid
          (evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1) rcBaseAddr passVals kcfg.exitArgs)
          rs (mCur.set stkIdx (.init (ab 0) .full stack')) arm64BufRawSem) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop bid
        (evalLoopParams (ab 0) st0 st1 rcBaseAddr (BitVec.ofNat 64 (8 * r)) passVals kcfg.params)
        rs mCur arm64BufRawSem := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _ hpos; omega
    | succ rem' ih =>
      intro r st0 st1 stk mCur hSum _ hfin0 hfin1 hLen hIn hSAt hRAt hC
      have hr : r < 24 := by omega
      let rcVal := keccakRoundConstants.getD r 0#64
      obtain ⟨scr, hScr⟩ := exists_scr_initSymSlots (s0 := st0) (s1 := st1) (rcVal := rcVal)
        (stack := stk) (by omega) kcfg.inSlots 0 (fun p hp => by rw [hLen]; exact hInBnd p hp) hIn
      rw [← map_denote_initK24 (ab 0) rcBaseAddr (BitVec.ofNat 64 (8 * r)) rcVal st0 st1 scr passVals kcfg.params]
      refine bufReaches_simKeccak24Chain hbdP hbdOut hbdE hr hNeIdx hStkLen64 fuel bid
        (kcfg.params.map fun p => .base p.initKVal) (initSymSlots 0 kcfg.inSlots) stk mCur
        hchain hLen hInitDisj hInitSub hScr hSAt hRAt fun stk1 hL1 hOut1 hP1 => ?_
      have hCurLt : stkIdx < mCur.length := (List.getElem?_eq_some_iff.mp hSAt).1
      by_cases hlast : r = 23
      · have hne : (BitVec.ofNat 64 (8 * r) + 8#64 != 0xc0#64) = false := by subst hlast; exact bne_0xc0_false_23
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hfin0' : keccakF1600Round st0 rcVal = keccakF1600 s0 := by
          rw [← hfin0, keccakRoundFrom_step hr st0]; simp only [hlast, rcVal]; exact (keccakRoundFrom_24 _).symm
        have hfin1' : keccakF1600Round st1 rcVal = keccakF1600 s1 := by
          rw [← hfin1, keccakRoundFrom_step hr st1]; simp only [hlast, rcVal]; exact (keccakRoundFrom_24 _).symm
        rw [hfin0', hfin1'] at hOut1 ⊢
        exact hC stk1 hL1 hOut1 hP1
      · have hr1 : r + 1 < 24 := by omega
        have hne : (BitVec.ofNat 64 (8 * r) + 8#64 != 0xc0#64) = true := bne_0xc0_true_of_lt hr1
        simp only [hne, ↓reduceIte]; rw [bv64_eight_mul_succ]
        refine ih (r + 1) (keccakF1600Round st0 rcVal) (keccakF1600Round st1 rcVal)
          stk1 (mCur.set stkIdx (.init (ab 0) .full stk1)) (by omega) (by omega)
          (by rw [← keccakRoundFrom_step hr st0]; exact hfin0)
          (by rw [← keccakRoundFrom_step hr st1]; exact hfin1)
          hL1 (hOutToIn _ _ stk1 hOut1) (List.getElem?_set_self hCurLt)
          (by rw [List.getElem?_set_ne hNeIdx, hRAt]) fun stack' hL' hOut' hP' => ?_
        rw [List.set_set]
        exact hC stack' hL' hOut' (fun i hi => by rw [hP' i hi, hP1 i hi])
  exact hInd 24 0 s0 s1 stack m rfl (by decide) (keccakRoundFrom_zero s0) (keccakRoundFrom_zero s1)
    hStkLen hInSlots hStkAt hRcAt hCont

/-- Flat-stack `jump` (total, partial, or coinductive) Keccak-24 theorem from `checkKeccak24Flat`. -/
theorem jump_keccak24_flat_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {jump : BlockId → List Val → SepProp}
    (hStep : ∀ b vs,
      wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit jump b vs ⊢ jump b vs)
    {bid exitBid : BlockId} {stkLen fuel : Nat}
    (kcfg : KeccakLoopCfg)
    (hchk : checkKeccak24Flat fn bid exitBid stkLen kcfg fuel = true)
    (hStkLen64 : stkLen ≤ 2 ^ 64)
    {rcBaseAddr : BitVec 64} {dqRc : Dfrac} {s0 s1 : KeccakState}
    {passVals : List Val} {stack : List (BitVec 8)} {F : SepProp}
    (hStkLen : stack.length = stkLen)
    (hInSlots : ∀ p ∈ kcfg.inSlots, ∀ k, p.2 = some k →
      (stack.drop p.1.toNat).take 16 = leBytes128 (dualLane s0 s1 k))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = stkLen →
      (∀ p ∈ kcfg.outSlots, ∀ k, p.2 = some k →
        (stack'.drop p.1.toNat).take 16 = leBytes128 (dualLane (keccakF1600 s0) (keccakF1600 s1) k)) →
      (∀ i, (∀ o ∈ kcfg.slots.map Prod.fst, i < o ∨ o + 16 ≤ i) → stack'[i]? = stack[i]?) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo rcBaseAddr dqRc keccakRcAtom.bytes ∗ F) ⊢
        jump exitBid (evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1) rcBaseAddr passVals kcfg.exitArgs)) :
    (ptsTo (ab 0) .full stack ∗ ptsTo rcBaseAddr dqRc keccakRcAtom.bytes ∗ F) ⊢
      jump bid (evalLoopParams (ab 0) s0 s1 rcBaseAddr 0#64 passVals kcfg.params) := by
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ stack' : List (BitVec 8),
      stack'.length = stkLen ∧
      (∀ p ∈ kcfg.outSlots, ∀ k, p.2 = some k →
        (stack'.drop p.1.toNat).take 16 = leBytes128 (dualLane (keccakF1600 s0) (keccakF1600 s1) k)) ∧
      (∀ i, (∀ o ∈ kcfg.slots.map Prod.fst, i < o ∨ o + 16 ≤ i) → stack'[i]? = stack[i]?) ∧
      out = .jump exitBid (evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1) rcBaseAddr passVals kcfg.exitArgs) [] ∧
      m' = [.init (ab 0) .full stack', .init rcBaseAddr dqRc keccakRcAtom.bytes]
  have hReach := bufReaches_keccak24_of_check (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase)
    (Stop := Stop) kcfg hchk (stkIdx := 0) (rcIdx := 1) (by decide) hStkLen64 hStkLen hInSlots
    (m := [.init (ab 0) .full stack, .init rcBaseAddr dqRc keccakRcAtom.bytes]) rfl rfl
    fun stack' hL hO hP => BufReaches.done _ _ _ _ ⟨stack', hL, hO, hP, rfl, rfl⟩
  have hMemEq : ∀ bs : List (BitVec 8),
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full bs, .init rcBaseAddr dqRc keccakRcAtom.bytes] ∗ F) =
        (ptsTo (ab 0) .full bs ∗ ptsTo rcBaseAddr dqRc keccakRcAtom.bytes ∗ F) := fun bs => by
    dsimp only [interpBufMem, ProofLib.Core.V5.interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
    rw [AtomSep.sepConj_emp, sepConj_assoc]
  have hLift := jump_of_bufReaches (F := F) hStep hReach
    (fun _ _ _ _ ⟨stk', hL, hO, hP, hOut, hM'⟩ => by cases hOut; subst hM'; rw [hMemEq]; exact hCont stk' hL hO hP)
    (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
  rwa [hMemEq] at hLift

/-- Total-mode (`wpBlockTerm`) flat-stack Keccak-24 theorem from `checkKeccak24Flat`. -/
theorem wpBlockTerm_keccak24_flat_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {bid exitBid : BlockId} {stkLen fuel : Nat}
    (kcfg : KeccakLoopCfg)
    (hchk : checkKeccak24Flat fn bid exitBid stkLen kcfg fuel = true)
    (hStkLen64 : stkLen ≤ 2 ^ 64)
    {rcBaseAddr : BitVec 64} {dqRc : Dfrac} {s0 s1 : KeccakState}
    {passVals : List Val} {stack : List (BitVec 8)} {F : SepProp}
    (hStkLen : stack.length = stkLen)
    (hInSlots : ∀ p ∈ kcfg.inSlots, ∀ k, p.2 = some k →
      (stack.drop p.1.toNat).take 16 = leBytes128 (dualLane s0 s1 k))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = stkLen →
      (∀ p ∈ kcfg.outSlots, ∀ k, p.2 = some k →
        (stack'.drop p.1.toNat).take 16 = leBytes128 (dualLane (keccakF1600 s0) (keccakF1600 s1) k)) →
      (∀ i, (∀ o ∈ kcfg.slots.map Prod.fst, i < o ∨ o + 16 ≤ i) → stack'[i]? = stack[i]?) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo rcBaseAddr dqRc keccakRcAtom.bytes ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit exitBid
          (evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1) rcBaseAddr passVals kcfg.exitArgs)) :
    (ptsTo (ab 0) .full stack ∗ ptsTo rcBaseAddr dqRc keccakRcAtom.bytes ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid
        (evalLoopParams (ab 0) s0 s1 rcBaseAddr 0#64 passVals kcfg.params) :=
  jump_keccak24_flat_of_check
    (fun b vs => wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b vs)
    kcfg hchk hStkLen64 hStkLen hInSlots hCont

/-- Partial/divergence-mode (`wpBlockPartial`) flat-stack Keccak-24 theorem from `checkKeccak24Flat`. -/
theorem wpBlockPartial_keccak24_flat_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {bid exitBid : BlockId} {stkLen fuel : Nat}
    (kcfg : KeccakLoopCfg)
    (hchk : checkKeccak24Flat fn bid exitBid stkLen kcfg fuel = true)
    (hStkLen64 : stkLen ≤ 2 ^ 64)
    {rcBaseAddr : BitVec 64} {dqRc : Dfrac} {s0 s1 : KeccakState}
    {passVals : List Val} {stack : List (BitVec 8)} {F : SepProp}
    (hStkLen : stack.length = stkLen)
    (hInSlots : ∀ p ∈ kcfg.inSlots, ∀ k, p.2 = some k →
      (stack.drop p.1.toNat).take 16 = leBytes128 (dualLane s0 s1 k))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = stkLen →
      (∀ p ∈ kcfg.outSlots, ∀ k, p.2 = some k →
        (stack'.drop p.1.toNat).take 16 = leBytes128 (dualLane (keccakF1600 s0) (keccakF1600 s1) k)) →
      (∀ i, (∀ o ∈ kcfg.slots.map Prod.fst, i < o ∨ o + 16 ≤ i) → stack'[i]? = stack[i]?) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo rcBaseAddr dqRc keccakRcAtom.bytes ∗ F) ⊢
        wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit exitBid
          (evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1) rcBaseAddr passVals kcfg.exitArgs)) :
    (ptsTo (ab 0) .full stack ∗ ptsTo rcBaseAddr dqRc keccakRcAtom.bytes ∗ F) ⊢
      wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid
        (evalLoopParams (ab 0) s0 s1 rcBaseAddr 0#64 passVals kcfg.params) :=
  jump_keccak24_flat_of_check
    (fun b vs => wpBlockPartial_fold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b vs)
    kcfg hchk hStkLen64 hStkLen hInSlots hCont

/-! ### 3.3 Per-Slot `loopSlotsProp` Soundness (`jump`, `wpBlockTerm`, `wpBlockPartial`) -/

private theorem slotsProp_pull_pub (ab0 : BitVec 64) (lanes scr : Nat → BitVec 128) (rcVal : BitVec 64)
    {off : BitVec 64} {slots rem : List (BitVec 64 × KExpr)} {e : KExpr}
    (hpull : slotPull off slots = some (e, rem)) :
    slotsProp ab0 lanes scr rcVal slots =
      (ptsTo (ab0 + off) .full (leBytes128 (e.eval lanes scr rcVal)) ∗
       slotsProp ab0 lanes scr rcVal rem) := by
  induction slots generalizing rem with
  | nil => simp [slotPull] at hpull
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩; unfold slotPull at hpull
    split at hpull
    · next heq => have hk : k = off := eq_of_beq heq; cases hpull; subst hk; rfl
    · cases htl : slotPull off tl with
      | none => simp [htl] at hpull
      | some p =>
        rcases p with ⟨e', rem'⟩
        simp only [htl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpull
        rcases hpull with ⟨rfl, rfl⟩
        simp only [slotsProp, ih htl]
        rw [← sepConj_assoc, sepConj_comm (ptsTo (ab0 + k) _ _), sepConj_assoc]

private theorem slotsProp_of_checkFinalSlots_pub (ab0 : BitVec 64) (s0 s1 : KeccakState)
    (scr : Nat → BitVec 128) (rcVal : BitVec 64)
    (specSlots : List (BitVec 64 × Option Nat)) (cur : List (BitVec 64 × KExpr))
    (hbd : specSlots.all (fun | (_, some k) => Nat.blt k 25 | _ => true) = true)
    (hchk : checkFinalSlots specSlots cur = true) :
    slotsProp ab0 (dualLane s0 s1) scr rcVal cur ⊢
      loopSlotsProp ab0 (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal) specSlots := by
  induction specSlots generalizing cur with
  | nil => simp only [checkFinalSlots, List.isEmpty_iff] at hchk; subst hchk; exact Entails.refl _
  | cons hd tl ih =>
    rcases hd with ⟨off, optLane⟩
    simp only [List.all_cons, Bool.and_eq_true] at hbd
    unfold checkFinalSlots at hchk
    cases hpull : slotPull off cur with
    | none => rw [hpull] at hchk; cases hchk
    | some p =>
      rcases p with ⟨e, rem⟩; rw [hpull] at hchk; simp only [Bool.and_eq_true] at hchk
      rw [slotsProp_pull_pub ab0 (dualLane s0 s1) scr rcVal hpull]
      cases optLane with
      | none =>
        exact AtomSep.sepConj_mono (KeccakNeonPermute.ptsTo_to_scratchSlot128 _ _) (ih rem hbd.2 hchk.2)
      | some k =>
        have heq : e = keccakSpecRound k := eq_of_beq hchk.1
        rw [heq, eval_keccakSpecRound s0 s1 scr rcVal (Nat.blt_eq.mp hbd.1)]
        exact AtomSep.sepConj_mono (Entails.refl _) (ih rem hbd.2 hchk.2)

private theorem loopSlotsProp_outToIn (ab0 : BitVec 64) (s0 s1 : KeccakState)
    (slots : List (Nat × Option Nat × Option Nat))
    (hValid : slots.all (fun (_, inL, outL) =>
      (match inL with | none => true | some k => Nat.blt k 25 && (outL == some k)) &&
      (match outL with | none => true | some k => Nat.blt k 25)) = true) :
    loopSlotsProp ab0 s0 s1 (slots.map fun (o, _, outL) => (BitVec.ofNat 64 o, outL)) ⊢
      loopSlotsProp ab0 s0 s1 (slots.map fun (o, inL, _) => (BitVec.ofNat 64 o, inL)) := by
  induction slots with
  | nil => exact Entails.refl _
  | cons hd tl ih =>
    rcases hd with ⟨o, inL, outL⟩
    simp only [List.all_cons, Bool.and_eq_true] at hValid
    simp only [List.map_cons]
    cases inL with
    | none =>
      cases outL with
      | none => exact AtomSep.sepConj_mono (Entails.refl _) (ih hValid.2)
      | some k => exact AtomSep.sepConj_mono (KeccakNeonPermute.ptsTo_to_scratchSlot128 _ _) (ih hValid.2)
    | some k =>
      have hInV := hValid.1.1
      simp only [Bool.and_eq_true] at hInV
      have hOut : outL = some k := eq_of_beq hInV.2
      rw [hOut]; exact AtomSep.sepConj_mono (Entails.refl _) (ih hValid.2)

private theorem open_loopSlotsProp_pub {P : SepProp} (ab0 : BitVec 64) (s0 s1 : KeccakState)
    (rcVal : BitVec 64) (specSlots : List (BitVec 64 × Option Nat))
    (nextId : Nat) (scr0 : Nat → BitVec 128)
    (hbody : ∀ scr : Nat → BitVec 128, (∀ id, id < nextId → scr id = scr0 id) →
      slotsProp ab0 (dualLane s0 s1) scr rcVal (initSymSlots nextId specSlots) ⊢ P) :
    loopSlotsProp ab0 s0 s1 specSlots ⊢ P := by
  induction specSlots generalizing nextId scr0 P with
  | nil => exact hbody scr0 (fun _ _ => rfl)
  | cons hd tl ih =>
    rcases hd with ⟨off, optLane⟩
    cases optLane with
    | some k =>
      dsimp only [loopSlotsProp]; ipm enter as [h1, hrest]
      ipm have hrun consuming hrest by ih nextId scr0 (fun scr hscr => by
          ipm enter as htl; ipm intro hhd; ipm goal apply by hbody scr hscr
          dsimp only [initSymSlots, slotsProp, KExpr.eval]; ipm frame)
        (P := ptsTo (ab0 + off) .full (leBytes128 (dualLane s0 s1 k)) -∗ P)
      ipm goal apply hyp hrun; ipm goal exact h1
    | none =>
      dsimp only [loopSlotsProp, scratchSlot128]; ipm enter as [exists v, h1, hrest]
      ipm have hrun consuming hrest by ih (nextId + 1) (fun id => if id = nextId then v else scr0 id)
          (fun scr hscr => by
            ipm enter as htl; ipm intro hhd
            have hspec := hbody scr (fun id hid => by
              have h1 := hscr id (Nat.lt_trans hid (Nat.lt_succ_self nextId))
              simpa [show id ≠ nextId by omega] using h1)
            dsimp only [initSymSlots, slotsProp, KExpr.eval] at hspec
            rw [show scr nextId = v by simpa using hscr nextId (Nat.lt_succ_self nextId)] at hspec
            ipm goal apply by hspec; ipm frame)
        (P := ptsTo (ab0 + off) .full (leBytes128 v) -∗ P)
      ipm goal apply hyp hrun; ipm goal exact h1

private theorem wpOps_of_simKeccak24Ops
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rcBaseAddr rcOffVal rcVal : BitVec 64}
    {lanes scr : Nat → BitVec 128} {passVals : List Val}
    {ops : List Op} {env env' : List K24Val} {slots slots' : List (BitVec 64 × KExpr)}
    {K : List Val → SepProp}
    (hsim : simKeccak24Ops ops env slots = some (env', slots')) :
    (ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
     slotsProp (ab 0) lanes scr rcVal slots ∗
     (ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
      slotsProp (ab 0) lanes scr rcVal slots' -∗
      K (env'.map (K24Val.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals)))) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit ops
      (env.map (K24Val.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals)) K := by
  induction ops generalizing env slots with
  | nil =>
    simp only [simKeccak24Ops, Option.some.injEq, Prod.mk.injEq] at hsim; rcases hsim with ⟨rfl, rfl⟩
    refine ProofLib.Arm64.V4.wpOps_nil_erased ?_
    ipm enter as [hrc, hslots, hK]; ipm goal apply hyp hK; ipm frame
  | cons op rest ih =>
    match op, hsim with
    | .pure pOp argIdxs, hsim =>
      dsimp only [simKeccak24Ops] at hsim; split at hsim <;> try cases hsim
      rename_i v hp
      have heval := simKeccak24Pure_sound envCtx.symAddr ab cfg.tlsBase rcBaseAddr rcOffVal rcVal lanes scr passVals hp
      rw [map_k24EnvGet_eq_envGetList] at heval
      exact ProofLib.Arm64.V4.wpOps_cons_pure_val_erased heval (ih hsim)
    | .isaRaw r argIdxs, hsim =>
      dsimp only [simKeccak24Ops] at hsim; split at hsim <;> try cases hsim
      rename_i v hr
      obtain ⟨hge, hne, ⟨_, _, _, htbl⟩, hev⟩ := simKeccak24Raw_sound (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals hr
      rw [map_k24EnvGet_eq_envGetList] at hev
      exact ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 hge hne htbl rfl hev (ih hsim)
    | .load .w64 addrIdx, hsim =>
      dsimp only [simKeccak24Ops] at hsim; split at hsim <;> try cases hsim
      rename_i ha
      refine ProofLib.Arm64.V4.wpOps_cons_load_val_erased
        (by rw [denote_k24EnvGet, ha]; rfl) (AtomSep.Pure.leBytes64_length rcVal)
        (ProofLib.V4.Tactics.val_decodeLE_w64 rcVal) (Entails.trans (by sep_perm) (ih hsim))
    | .load .w128 addrIdx, hsim =>
      dsimp only [simKeccak24Ops] at hsim; split at hsim <;> try cases hsim
      rename_i off ha; split at hsim <;> try cases hsim
      rename_i e rem hp
      have hsp := slotsProp_pull_pub (ab 0) lanes scr rcVal hp
      refine Entails.trans (by rw [hsp]; sep_perm)
        (ProofLib.Arm64.V4.wpOps_cons_load_val_erased (w := .w128)
          (addr := ab 0 + off) (dq := .full) (bs := leBytes128 (e.eval lanes scr rcVal))
          (P := ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
            slotsProp (ab 0) lanes scr rcVal rem ∗
            (ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
             slotsProp (ab 0) lanes scr rcVal slots' -∗
             K (env'.map (K24Val.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals))))
          (by rw [denote_k24EnvGet, ha]; rfl) (AtomSep.Pure.leBytes128_length _)
          (ProofLib.V4.Tactics.val_decodeLE_w128 _) (Entails.trans (by rw [hsp]; sep_perm) (ih hsim)))
    | .store .w128 addrIdx valIdx, hsim =>
      dsimp only [simKeccak24Ops] at hsim; split at hsim <;> try cases hsim
      rename_i off eNew ha hv; split at hsim <;> try cases hsim
      rename_i eOld rem hp
      have hsp := slotsProp_pull_pub (ab 0) lanes scr rcVal hp
      refine Entails.trans (by rw [hsp]; sep_perm)
        (ProofLib.Arm64.V4.wpOps_cons_store_full_erased (w := .w128)
          (addr := ab 0 + off) (oldBs := leBytes128 (eOld.eval lanes scr rcVal))
          (P := ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
            slotsProp (ab 0) lanes scr rcVal rem ∗
            (ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
             slotsProp (ab 0) lanes scr rcVal slots' -∗
             K (env'.map (K24Val.denote (ab 0) rcBaseAddr rcOffVal rcVal lanes scr passVals))))
          (by rw [denote_k24EnvGet, ha]; rfl) (AtomSep.Pure.leBytes128_length _) ?_)
      rw [denote_k24EnvGet, hv]; dsimp only [K24Val.denote, KVal.denote]
      rw [ProofLib.V4.Tactics.val_encodeLE_w128]
      exact Entails.trans (by dsimp only [slotsProp]; sep_perm) (ih hsim)

private theorem simKeccak24Chain_jump_sound
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {jump : BlockId → List Val → SepProp}
    (hStep : ∀ b vs,
      wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit jump b vs ⊢ jump b vs)
    {hdrBid exitBid : BlockId} {kcfg : KeccakLoopCfg}
    (hbdP : kcfg.params.all (fun | .lane k => Nat.blt k 25 | _ => true) = true)
    (hbdOut : kcfg.outSlots.all (fun | (_, some k) => Nat.blt k 25 | _ => true) = true)
    (hbdE : kcfg.exitArgs.all (fun | .lane k => Nat.blt k 25 | _ => true) = true)
    {rcBaseAddr rcOffVal rcVal : BitVec 64} {s0 s1 : KeccakState}
    {scr : Nat → BitVec 128} {passVals : List Val} :
    ∀ (fuel : Nat) (bid : BlockId) (sargs : List K24Val) (slots : List (BitVec 64 × KExpr)),
      simKeccak24Chain fn hdrBid exitBid kcfg fuel bid sargs.reverse slots = true →
      (ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
       slotsProp (ab 0) (dualLane s0 s1) scr rcVal slots ∗
       (ptsTo (rcBaseAddr + rcOffVal) .discarded (leBytes64 rcVal) ∗
        loopSlotsProp (ab 0) (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal) kcfg.outSlots -∗
        if (rcOffVal + 8#64) != 0xc0#64 then
          jump hdrBid (evalLoopParams (ab 0) (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal)
            rcBaseAddr (rcOffVal + 8#64) passVals kcfg.params)
        else
          jump exitBid (evalLoopExitArgs (ab 0) (keccakF1600Round s0 rcVal) (keccakF1600Round s1 rcVal)
            rcBaseAddr passVals kcfg.exitArgs))) ⊢
      jump bid (sargs.map (K24Val.denote (ab 0) rcBaseAddr rcOffVal rcVal (dualLane s0 s1) scr passVals))
  | 0, _, _, _, hchk => by simp [simKeccak24Chain] at hchk
  | fuel + 1, bid, sargs, slots, hchk => by
    simp only [simKeccak24Chain] at hchk
    cases hblk : fn.blocks[bid]? with
    | none => simp [hblk] at hchk
    | some blk =>
      simp only [hblk] at hchk
      cases hsim : simKeccak24Ops blk.ops sargs.reverse slots with
      | none => simp [hsim] at hchk
      | some st =>
        rcases st with ⟨env', slots'⟩; simp only [hsim] at hchk
        refine Entails.trans (wpBlockStep_enter_arm64 hblk ?_) (hStep bid _)
        rw [← List.map_reverse]
        ipm enter as [hrc, hslots, hcont]
        ipm goal apply by wpOps_of_simKeccak24Ops hsim
        ipm goal split left [hrc]; · ipm goal exact hrc
        ipm goal split left [hslots]; · ipm goal exact hslots
        ipm intro [hrc, hslots']
        cases hterm : blk.term with
        | br tgt argIdxs =>
          simp only [hterm] at hchk; ipm exit; simp only [wpTerm]
          rw [← map_k24EnvGet_eq_envGetList]
          ipm enter as [_, [hcont, hrc], hslots']
          ipm goal apply by simKeccak24Chain_jump_sound hStep hbdP hbdOut hbdE fuel tgt
            (argIdxs.map (k24EnvGet env')) slots' hchk
          ipm frame
        | condBr cIdx tBid tArgs fBid fArgs =>
          simp only [hterm, Bool.and_eq_true, beq_iff_eq] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨hTBid, hFBid⟩, hc⟩, htargs⟩, hfargs⟩, hfinalSlots⟩
          ipm exit
          rw [← ProofLib.Arm64.V4.arm64V4Arch_logic_entails]
          refine ProofLib.V4.Tactics.wpTerm_condBr_split_erased ?_ ?_ <;> intro hbr
          · rw [ProofLib.Arm64.V4.arm64V4Arch_logic_entails]
            rw [denote_k24EnvGet, hc] at hbr
            have hne : ((rcOffVal + 8#64) != 0xc0#64) = true := hbr
            rw [hTBid, ← map_k24EnvGet_eq_envGetList, htargs, map_denote_nextK24 _ _ _ _ _ _ _ _ _ hbdP]
            simp only [hne, ↓reduceIte]
            ipm enter as [_, [hcont, hrc], hslots']
            ipm have hslotsNext consuming hslots' by
              slotsProp_of_checkFinalSlots_pub (ab 0) s0 s1 scr rcVal kcfg.outSlots slots' hbdOut hfinalSlots
            ipm goal apply hyp hcont; ipm frame
          · rw [ProofLib.Arm64.V4.arm64V4Arch_logic_entails]
            rw [denote_k24EnvGet, hc] at hbr
            have hne : ((rcOffVal + 8#64) != 0xc0#64) = false := hbr
            rw [hFBid, ← map_k24EnvGet_eq_envGetList, hfargs, map_denote_exitK24 _ _ _ _ _ _ _ _ _ hbdE]
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            ipm enter as [_, [hcont, hrc], hslots']
            ipm have hslotsNext consuming hslots' by
              slotsProp_of_checkFinalSlots_pub (ab 0) s0 s1 scr rcVal kcfg.outSlots slots' hbdOut hfinalSlots
            ipm goal apply hyp hcont; ipm frame
        | _ => simp [hterm] at hchk

/-- Per-slot (`loopSlotsProp`) 24-round `Keccak-f[1600]` loop theorem for any `wpBlockStep`-closed `jump`. -/
theorem jump_keccak24_slots_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {pl : LinkPlacement} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {jump : BlockId → List Val → SepProp}
    (hStep : ∀ b vs,
      wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit jump b vs ⊢ jump b vs)
    {bid exitBid : BlockId} {fuel : Nat}
    (kcfg : KeccakLoopCfg)
    (hchk : checkKeccak24 fn bid exitBid kcfg fuel = true)
    (s0 s1 : KeccakState) (passVals : List Val) :
    (RODataAtomLoaded keccakRcAtom pl ∗
     loopSlotsProp (ab 0) s0 s1 kcfg.inSlots ∗
     ((RODataAtomLoaded keccakRcAtom pl ∗
       loopSlotsProp (ab 0) (keccakF1600 s0) (keccakF1600 s1) kcfg.outSlots) -∗
      jump exitBid (evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1)
        (pl.atomAddr keccakRcAtom.id) passVals kcfg.exitArgs))) ⊢
    jump bid (evalLoopParams (ab 0) s0 s1 (pl.atomAddr keccakRcAtom.id) 0#64 passVals kcfg.params) := by
  simp only [checkKeccak24, KeccakLoopCfg.valid, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hbdP, hbdE⟩, hSlotsOk⟩, hchain⟩
  rw [simKeccak24ChainFast_eq fn bid exitBid kcfg fuel bid _ (ChunkEnv.equiv_ofArgs _)] at hchain
  have hbdOut : kcfg.outSlots.all (fun | (_, some k) => Nat.blt k 25 | _ => true) = true := by
    rw [KeccakLoopCfg.outSlots, List.all_map, List.all_eq_true]
    intro p hp; rcases p with ⟨o, inL, outL⟩
    have h1 := List.all_eq_true.mp hSlotsOk (o, inL, outL) hp; simp only [Bool.and_eq_true] at h1
    cases outL <;> exact h1.2
  let rcA := pl.atomAddr keccakRcAtom.id
  let contProp := (RODataAtomLoaded keccakRcAtom pl ∗
    loopSlotsProp (ab 0) (keccakF1600 s0) (keccakF1600 s1) kcfg.outSlots) -∗
    jump exitBid (evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1) rcA passVals kcfg.exitArgs)
  have hInd : ∀ (rem r : Nat) (st0 st1 : KeccakState),
      r + rem = 24 → 0 < rem →
      keccakRoundFrom r st0 = keccakF1600 s0 → keccakRoundFrom r st1 = keccakF1600 s1 →
      (RODataAtomLoaded keccakRcAtom pl ∗ loopSlotsProp (ab 0) st0 st1 kcfg.inSlots ∗ contProp) ⊢
      jump bid (evalLoopParams (ab 0) st0 st1 rcA (BitVec.ofNat 64 (8 * r)) passVals kcfg.params) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ hpos; omega
    | succ rem' ih =>
      intro r st0 st1 hSum _ hfin0 hfin1
      have hr : r < 24 := by omega
      let rcVal := keccakRoundConstants.getD r 0#64
      ipm enter as [hrc, hslots, hcont]
      ipm have [hrc, hrcSlot] consuming hrc by roData_keccakRc_ptsTo pl hr
      ipm have hrun consuming hslots by
        open_loopSlotsProp_pub (ab 0) st0 st1 rcVal kcfg.inSlots 0 (fun _ => 0#128) (fun scr _ => by
          ipm enter as hslots'; ipm intro [hrc, hrcSlot, hcont]
          rw [← map_denote_initK24 (ab 0) rcA (BitVec.ofNat 64 (8 * r)) rcVal st0 st1 scr passVals kcfg.params]
          ipm goal apply by simKeccak24Chain_jump_sound hStep hbdP hbdOut hbdE fuel bid
            (kcfg.params.map fun p => .base p.initKVal) _ hchain
          ipm goal split left [hrcSlot]; · ipm goal exact hrcSlot
          ipm goal split left [hslots']; · ipm goal exact hslots'
          ipm intro [_hrcSlot, hslotsNext]
          by_cases hlast : r = 23
          · have hne : (BitVec.ofNat 64 (8 * r) + 8#64 != 0xc0#64) = false := by subst hlast; exact bne_0xc0_false_23
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            have hfin0' : keccakF1600Round st0 rcVal = keccakF1600 s0 := by
              rw [← hfin0, keccakRoundFrom_step hr st0]; simp only [hlast, rcVal]; exact (keccakRoundFrom_24 _).symm
            have hfin1' : keccakF1600Round st1 rcVal = keccakF1600 s1 := by
              rw [← hfin1, keccakRoundFrom_step hr st1]; simp only [hlast, rcVal]; exact (keccakRoundFrom_24 _).symm
            rw [hfin0', hfin1']; dsimp only [contProp] at *; ipm goal apply hyp hcont; ipm frame
          · have hr1 : r + 1 < 24 := by omega
            have hne : (BitVec.ofNat 64 (8 * r) + 8#64 != 0xc0#64) = true := bne_0xc0_true_of_lt hr1
            simp only [hne, ↓reduceIte]; rw [bv64_eight_mul_succ]
            ipm have hslotsIn consuming hslotsNext by
              loopSlotsProp_outToIn (ab 0) (keccakF1600Round st0 rcVal) (keccakF1600Round st1 rcVal) kcfg.slots hSlotsOk
            ipm goal apply by ih (r + 1) (keccakF1600Round st0 rcVal) (keccakF1600Round st1 rcVal)
              (by omega) (by omega) (by rw [← keccakRoundFrom_step hr st0]; exact hfin0)
              (by rw [← keccakRoundFrom_step hr st1]; exact hfin1)
            ipm frame)
        (P := (RODataAtomLoaded keccakRcAtom pl ∗ ptsTo (rcA + BitVec.ofNat 64 (8 * r)) .discarded (leBytes64 rcVal) ∗ contProp) -∗
          jump bid (evalLoopParams (ab 0) st0 st1 rcA (BitVec.ofNat 64 (8 * r)) passVals kcfg.params))
      ipm goal apply hyp hrun; ipm frame
  exact hInd 24 0 s0 s1 rfl (by decide) (keccakRoundFrom_zero s0) (keccakRoundFrom_zero s1)

/-- Total-mode (`wpBlockTerm`) per-slot Keccak-24 theorem (generalizes `KeccakNeonPermute` to WBR slots). -/
theorem wpBlockTerm_keccak24_slots_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {pl : LinkPlacement} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {bid exitBid : BlockId} {fuel : Nat}
    (kcfg : KeccakLoopCfg)
    (hchk : checkKeccak24 fn bid exitBid kcfg fuel = true)
    (s0 s1 : KeccakState) (passVals : List Val) :
    (RODataAtomLoaded keccakRcAtom pl ∗
     loopSlotsProp (ab 0) s0 s1 kcfg.inSlots ∗
     ((RODataAtomLoaded keccakRcAtom pl ∗
       loopSlotsProp (ab 0) (keccakF1600 s0) (keccakF1600 s1) kcfg.outSlots) -∗
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit exitBid
        (evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1)
          (pl.atomAddr keccakRcAtom.id) passVals kcfg.exitArgs))) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid
      (evalLoopParams (ab 0) s0 s1 (pl.atomAddr keccakRcAtom.id) 0#64 passVals kcfg.params) :=
  jump_keccak24_slots_of_check
    (fun b vs => wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b vs)
    kcfg hchk s0 s1 passVals

/-- Partial/divergence-mode (`wpBlockPartial`) per-slot Keccak-24 theorem with WBR slots. -/
theorem wpBlockPartial_keccak24_slots_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {pl : LinkPlacement} {fn : V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {bid exitBid : BlockId} {fuel : Nat}
    (kcfg : KeccakLoopCfg)
    (hchk : checkKeccak24 fn bid exitBid kcfg fuel = true)
    (s0 s1 : KeccakState) (passVals : List Val) :
    (RODataAtomLoaded keccakRcAtom pl ∗
     loopSlotsProp (ab 0) s0 s1 kcfg.inSlots ∗
     ((RODataAtomLoaded keccakRcAtom pl ∗
       loopSlotsProp (ab 0) (keccakF1600 s0) (keccakF1600 s1) kcfg.outSlots) -∗
      wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit exitBid
        (evalLoopExitArgs (ab 0) (keccakF1600 s0) (keccakF1600 s1)
          (pl.atomAddr keccakRcAtom.id) passVals kcfg.exitArgs))) ⊢
    wpBlockPartial arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid
      (evalLoopParams (ab 0) s0 s1 (pl.atomAddr keccakRcAtom.id) 0#64 passVals kcfg.params) :=
  jump_keccak24_slots_of_check
    (fun b vs => wpBlockPartial_fold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit b vs)
    kcfg hchk s0 s1 passVals

end

end LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
