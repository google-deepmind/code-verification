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
  | .pass i, .pass j => i == j
  | .sampled, .sampled => true
  | .slotPtr, .slotPtr => true
  | .wbPtr, .wbPtr => true
  | .sampledShl1, .sampledShl1 => true
  | .acc k, .acc k' => k == k'
  | .accShl1 k, .accShl1 k' => k == k'
  | .stAddr k, .stAddr k' => k == k'
  | .ldAddr i, .ldAddr j => i == j
  | .b8 i, .b8 j => i == j
  | .b64 i, .b64 j => i == j
  | .b32 i, .b32 j => i == j
  | .bShr4 i, .bShr4 j => i == j
  | .bShr4_64 i, .bShr4_64 j => i == j
  | .bShl4 i, .bShl4 j => i == j
  | .c32 c, .c32 c' => c == c'
  | .c64 c, .c64 c' => c == c'
  | .c16 c, .c16 c' => c == c'
  | .cSub c k, .cSub c' k' => c == c' && k == k'
  | .cEq c k, .cEq c' k' => c == c' && k == k'
  | .cNe c k, .cNe c' k' => c == c' && k == k'
  | .cUge3328 c, .cUge3328 c' => c == c'
  | .cLt c, .cLt c' => c == c'
  | .cGe c, .cGe c' => c == c'
  | .const64 v, .const64 v' => v == v'
  | .const32 v, .const32 v' => v == v'
  | .dead, .dead => true
  | _, _ => false

instance : BEq RVal := ⟨RVal.beq⟩

instance : LawfulBEq RVal where
  eq_of_beq {a b} h := by
    change RVal.beq a b = true at h
    cases a <;> cases b <;> simp [RVal.beq] at h ⊢ <;> exact h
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

@[expose] def checkRejNodes (fn : V4Fn) (exitBid : BlockId) (exitEnv : List RVal) : List RejNode → Bool
  | [] => true
  | node :: rest => checkRejNode fn exitBid exitEnv node rest && checkRejNodes fn exitBid exitEnv rest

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

@[expose] def checkRejLadder (fn : V4Fn) (base exitBid : BlockId)
    (initEnv exitEnv : List RVal) (fuel : Nat := 64) : Bool :=
  let nodes := buildRejNodesAuto fn base exitBid initEnv fuel
  match nodes with
  | n0 :: _ =>
    (n0 == { bid := base, envIn := initEnv, stage := 0, pend := none, accIsZero := true }) &&
    nodes.all (fun n => Nat.ble n.stage 16 && n.envIn.all RVal.isLive) &&
    exitEnv.all RVal.isLive && checkRejNodes fn exitBid exitEnv nodes
  | [] => false

@[expose] def checkRejLadderWith (fn : V4Fn) (base exitBid : BlockId)
    (initEnv exitEnv : List RVal) (topoBids : List BlockId) : Bool :=
  let nodes := buildRejNodesFromOrder fn base exitBid initEnv topoBids
  match nodes with
  | n0 :: _ =>
    (n0 == { bid := base, envIn := initEnv, stage := 0, pend := none, accIsZero := true }) &&
    nodes.all (fun n => Nat.ble n.stage 16 && n.envIn.all RVal.isLive) &&
    exitEnv.all RVal.isLive && checkRejNodes fn exitBid exitEnv nodes
  | [] => false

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
      checkRejNodes fn exitBid exitEnv nodes = true →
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
    simp only [checkRejNodes, Bool.and_eq_true] at hChk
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
    nodes hChk hLive n hMem acc hws polyBs rateBs m hAz hAccLe hPendLe hHwsLen hPolyLen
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
    nodes hChk hLive n hMem acc hws stkBs stkBs m hAz hAccLe hPendLe hHwsLen hStkLen
    (by omega) (by omega) (fun _ => ⟨rfl, rfl⟩) hSlot hStkAt hStkAt hCont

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
  obtain ⟨hMem, hLive, hChk⟩ := rejLadder_extract hLadder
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
  obtain ⟨hMem, hLive, hChk⟩ := rejLadder_extract hLadder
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
  | .base a, .base b => a.beq b | .const32 a, .const32 b => a == b | _, _ => false

instance : BEq K24Val := ⟨K24Val.beq⟩

instance : LawfulBEq K24Val where
  eq_of_beq {a b} h := by
    change K24Val.beq a b = true at h
    cases a <;> cases b <;> simp only [K24Val.beq, Bool.false_eq_true] at h
    · exact congrArg K24Val.base (eq_of_beq (show (_ == _) = true from h))
    · exact congrArg K24Val.const32 (beq_iff_eq.mp h)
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

@[expose] def KeccakLoopCfg.slotsDisjointIn (stkLen : Nat) : List Nat → Bool
  | [] => true
  | o :: rest =>
    Nat.ble (o + 16) stkLen &&
    rest.all (fun o' => Nat.ble (o + 16) o' || Nat.ble (o' + 16) o) &&
    KeccakLoopCfg.slotsDisjointIn stkLen rest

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

/-- Decidable checker for a 24-round NEON `Keccak-f[1600]` loop (`loopSlotsProp` mode). -/
@[expose] def checkKeccak24 (fn : V4Fn) (bid exitBid : BlockId)
    (cfg : KeccakLoopCfg) (fuel : Nat := 8) : Bool :=
  cfg.valid &&
  simKeccak24Chain fn bid exitBid cfg fuel bid
    (cfg.params.map (fun p => .base p.initKVal)).reverse (initSymSlots 0 cfg.inSlots)

/-- Decidable checker for a 24-round NEON `Keccak-f[1600]` loop on a flat stack of size `stkLen`. -/
@[expose] def checkKeccak24Flat (fn : V4Fn) (bid exitBid : BlockId) (stkLen : Nat)
    (cfg : KeccakLoopCfg) (fuel : Nat := 8) : Bool :=
  cfg.flatValid stkLen &&
  simKeccak24Chain fn bid exitBid cfg fuel bid
    (cfg.params.map (fun p => .base p.initKVal)).reverse (initSymSlots 0 cfg.inSlots)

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
    simp only [List.map_cons, KeccakLoopCfg.slotsDisjointIn, Bool.and_eq_true, Nat.ble_eq,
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
