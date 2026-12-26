/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Lowering.Cert
public import ProofLib.X86.Program.Tiers
public import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V5.MidProg.Rules

/-!
# Shared ProofLib V5 Stepping & Arithmetic Helpers for `MallocngX86`

Reusable low-level `wpOps` load/store combinators (avoiding `maxRecDepth` on
`Op.load .w8` / sub-word reads from packed `AsmCore.leBytes64` fields),
monotonicity of `checkX86AtomCert` under `stackNeed`, and common `BitVec`
identities shared by `UsableSize`, `AlignedAlloc`, `FreeImpl`, `MallocImpl`,
and `ReallocImpl`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.Program ProofLib.X86.Lowering
open AtomSep (Dfrac)
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Arithmetic & Bit-Extraction Helpers -/

public theorem add_neg2 (p : BitVec 64) : p - 2#64 = p + 0xfffffffffffffffe#64 := by bv_omega
public theorem add_neg3 (p : BitVec 64) : p - 3#64 = p + 0xfffffffffffffffd#64 := by bv_omega
public theorem add_neg4 (p : BitVec 64) : p - 4#64 = p + 0xfffffffffffffffc#64 := by bv_omega
public theorem add_neg5 (p : BitVec 64) : p - 5#64 = p + 0xfffffffffffffffb#64 := by bv_omega
public theorem add_neg16 (p : BitVec 64) : p - 16#64 = p + 0xfffffffffffffff0#64 := by bv_omega

public theorem trunc8_and15_eq_zero' {p : BitVec 64} (h : (p &&& 15#64) = 0#64) :
    (p.truncate 8 &&& 15#8 == 0#8) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' := congrArg (fun x : BitVec 64 => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi,
    show i < 64 by omega, decide_true, Bool.true_and] at hi' ⊢
  exact hi'

public theorem shl4_sext64_eq_mul16' {n : Nat} (hn : n ≤ 0xffff) :
    ((BitVec.ofNat 16 n).zeroExtend 32 <<< 4).signExtend 64 = BitVec.ofNat 64 (16 * n) := by
  have h1 : (BitVec.ofNat 16 n).zeroExtend 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : n < 65536),
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
  rw [h1]
  have h2 : (BitVec.ofNat 32 n <<< 4) = BitVec.ofNat 32 (16 * n) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 16 * n < 2 ^ 32)]; omega
  rw [h2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hlt : (BitVec.ofNat 32 (16 * n)).toNat < 2 ^ 31 := by
    simp [Nat.mod_eq_of_lt (by omega : 16 * n < 2 ^ 32)]; omega
  have hmsb : (BitVec.ofNat 32 (16 * n)).msb = false := by
    rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
  rw [hmsb]
  simp [Nat.mod_eq_of_lt (by omega : 16 * n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 16 * n < 2 ^ 64)]

public theorem bt_w32_false' {mask : BitVec 32} {idx : Nat} (hidx : idx < 32)
    (hfalse : mask.getLsbD idx = false) :
    (mask >>> ((BitVec.ofNat 32 idx).toNat % 32) &&& 1#32) = 0#32 := by
  have hmod : (BitVec.ofNat 32 idx).toNat % 32 = idx := by
    simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt hidx]
  rw [hmod]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and]
  cases i with
  | zero => simp [hfalse]
  | succ i' =>
    have : (1 : Nat).testBit (i' + 1) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [this]

public theorem bvInsertBits_0_16_and63 (x y : BitVec 64) :
    BitVec.truncate 32 (bvInsertBits 0 16 x y) &&& 63#32 = BitVec.truncate 32 y &&& 63#32 := by
  dsimp only [bvInsertBits]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
    hi, show i < 64 by omega, decide_true, Bool.true_and, Nat.sub_zero,
    show ¬(i < 0) by omega, decide_false, Bool.not_false]
  by_cases h6 : i < 6
  · have hM : (2 ^ 16 - 1 : Nat).testBit i = true := by
      have : (2 ^ 16 - 1 : Nat) = 65535 := by decide
      rw [this]; revert i h6; decide
    simp [hM]
  · have h63 : (63 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h63]

public theorem packMetaFlags_sc_insert16 {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hLastLt : lastIdx < 32) (hSc64 : sc < 64) :
    let flV := Pure.packMetaFlags lastIdx freeable sc mapPages
    BitVec.truncate W.w32.bits
      (bvInsertBits 0 16 (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV))
        (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV >>> 6))) &&& 63#32
    = BitVec.ofNat 32 sc := by
  dsimp only [W.bits]
  rw [bvInsertBits_0_16_and63]
  have hSc := packMetaFlags_sc (lastIdx := lastIdx) (freeable := freeable)
    (sc := sc) (mapPages := mapPages) hLastLt hSc64
  have hEq (v : BitVec 16) : BitVec.truncate 32 (BitVec.zeroExtend 64 v) &&& 63#32
      = BitVec.zeroExtend 32 (v &&& 63#16) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
      hi, show i < 64 by omega, decide_true, Bool.true_and]
    by_cases h16 : i < 16
    · simp [h16]
    · have h63 : (63 : Nat).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 16)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h16, h63]
  rw [hEq, hSc]; bv_omega

public theorem packMetaFlags_mmap_mask16 {lastIdx mapPages : Nat} {freeable : Bool}
    (hLastLt : lastIdx < 32) :
    let flV := Pure.packMetaFlags lastIdx freeable Pure.MMAP_SC mapPages
    (BitVec.truncate W.w16.bits (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV)) &&&
      4032#16 == 4032#16) = true := by
  have hSc := packMetaFlags_sc (lastIdx := lastIdx) (freeable := freeable)
    (sc := Pure.MMAP_SC) (mapPages := mapPages) hLastLt (by decide)
  dsimp only [W.bits]
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
    hi, show i < 64 by omega, decide_true, Bool.true_and]
  by_cases h1 : 6 ≤ i ∧ i < 12
  · have hBit := congrArg (fun x => x.getLsbD (i - 6)) hSc
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ofNat, show i - 6 < 16 by omega, show 6 + (i - 6) = i by omega,
      hi, decide_true, Bool.true_and] at hBit
    have h63 : (63 : Nat).testBit (i - 6) = true :=
      (by decide : ∀ k < 6, (63 : Nat).testBit k = true) (i - 6) (by omega)
    have hMmap : Pure.MMAP_SC.testBit (i - 6) = true :=
      (by decide : ∀ k < 6, Pure.MMAP_SC.testBit k = true) (i - 6) (by omega)
    rw [h63, hMmap, Bool.and_true] at hBit
    have h4032 : (4032 : Nat).testBit i = true :=
      (by decide : ∀ k < 12, 6 ≤ k → (4032 : Nat).testBit k = true) i h1.2 h1.1
    rw [hBit, h4032]; rfl
  · have h4032 : (4032 : Nat).testBit i = false :=
      (by decide : ∀ k < 16, ¬(6 ≤ k ∧ k < 12) → (4032 : Nat).testBit k = false) i hi h1
    simp [h4032]

/-! ## 3. Direct `wpOps` Sub-word & Full-word Load/Store Combinators -/

public theorem leBytes64_take1 (v : BitVec 64) :
    (AsmCore.leBytes64 v).take 1 = [v.truncate 8] := by
  simp only [AsmCore.leBytes64, List.take_succ_cons, List.take_zero]
  refine (List.cons.injEq ..).mpr ⟨?_, rfl⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

public theorem leBytes64_take2 (v : BitVec 64) :
    (AsmCore.leBytes64 v).take 2 = AsmCore.leBytes16 (v.truncate 16) := by
  simp only [AsmCore.leBytes64, AsmCore.leBytes16, List.take_succ_cons, List.take_zero]
  refine (List.cons.injEq ..).mpr ⟨?_, (List.cons.injEq ..).mpr ⟨?_, rfl⟩⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, show i < 16 by omega,
      decide_true, Bool.true_and, Nat.zero_add]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, show 8 + i < 16 by omega,
      decide_true, Bool.true_and]

public theorem wpOps_load_u8_w8 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {b : BitVec 8} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq [b] ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w8 b :: env) k) :
    (X86.ptsTo base dq [b] ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w8 addrVar :: rest) env k := by
  have hA : (envGet env addrVar).as64 = base + BitVec.ofNat 64 0 := by rw [hAddr]; bv_omega
  refine wpOps_load_slice_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w8) (off := 0) hA (by simp [MemW.bytes]) ?_
  rw [List.drop_zero, show MemW.w8.bytes = 1 from rfl, List.take_of_length_le (by simp),
    ProofLib.V4.Tactics.val_decodeLE_w8]
  exact hCont

public theorem wpOps_load_u64_lo8 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w8 (v.truncate 8) :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w8 addrVar :: rest) env k := by
  have hA : (envGet env addrVar).as64 = base + BitVec.ofNat 64 0 := by rw [hAddr]; bv_omega
  refine wpOps_load_slice_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w8) (off := 0) hA (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  rw [List.drop_zero, show MemW.w8.bytes = 1 from rfl, leBytes64_take1, ProofLib.V4.Tactics.val_decodeLE_w8]
  exact hCont

public theorem wpOps_load_u64_lo16 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w16 (v.truncate 16) :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w16 addrVar :: rest) env k := by
  have hA : (envGet env addrVar).as64 = base + BitVec.ofNat 64 0 := by rw [hAddr]; bv_omega
  refine wpOps_load_slice_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w16) (off := 0) hA (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  rw [List.drop_zero, show MemW.w16.bytes = 2 from rfl, leBytes64_take2, ProofLib.V4.Tactics.val_decodeLE_w16]
  exact hCont

public theorem wpOps_load_u64_w64 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w64 v :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w64 addrVar :: rest) env k := by
  have hA : (envGet env addrVar).as64 = base + BitVec.ofNat 64 0 := by rw [hAddr]; bv_omega
  refine wpOps_load_slice_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w64) (off := 0) hA (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  rw [List.drop_zero, show MemW.w64.bytes = 8 from rfl,
    List.take_of_length_le (by simp [AsmCore.leBytes64]), ProofLib.V4.Tactics.val_decodeLE_w64]
  exact hCont

public theorem wpOps_load_u32_w32 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 32} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes32 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w32 v :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes32 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w32 addrVar :: rest) env k := by
  have hA : (envGet env addrVar).as64 = base + BitVec.ofNat 64 0 := by rw [hAddr]; bv_omega
  refine wpOps_load_slice_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w32) (off := 0) hA (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  rw [List.drop_zero, show MemW.w32.bytes = 4 from rfl,
    List.take_of_length_le (by simp [AsmCore.leBytes32]), ProofLib.V4.Tactics.val_decodeLE_w32]
  exact hCont

public theorem wpOps_load_u16_w16 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 16} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes16 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w16 v :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes16 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w16 addrVar :: rest) env k := by
  have hA : (envGet env addrVar).as64 = base + BitVec.ofNat 64 0 := by rw [hAddr]; bv_omega
  refine wpOps_load_slice_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w16) (off := 0) hA (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  rw [List.drop_zero, show MemW.w16.bytes = 2 from rfl,
    List.take_of_length_le (by simp [AsmCore.leBytes16]), ProofLib.V4.Tactics.val_decodeLE_w16]
  exact hCont

public theorem wpOps_load_slice_u8_at {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {b : BitVec 8}
    {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hLt : off < bs.length) (hGet : bs[off]'hLt = b)
    (hCont : (X86.ptsTo base dq bs ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w8 b :: env) k) :
    (X86.ptsTo base dq bs ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w8 addrVar :: rest) env k := by
  refine wpOps_load_slice_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w8) (off := off) hAddr (by simp [MemW.bytes]; omega) ?_
  have hTake : (bs.drop off).take 1 = [b] := by
    rw [List.drop_eq_getElem_cons hLt]; simp [hGet]
  rw [show MemW.w8.bytes = 1 from rfl, hTake, ProofLib.V4.Tactics.val_decodeLE_w8]
  exact hCont

public theorem wpOps_store_u8_full {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {oldB b : BitVec 8} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w8 b)
    (hCont : (X86.ptsTo a .full [b] ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest env k) :
    (X86.ptsTo a .full [oldB] ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store .w8 addrVar valVar :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w8) hAddr rfl ?_
  rw [hVal, ProofLib.V4.Tactics.val_encodeLE_w8]; exact hCont

public theorem wpOps_store_u16_full {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {oldBs : List (BitVec 8)} {v : BitVec 16}
    {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : oldBs.length = 2)
    (hVal : envGet env valVar = .int .w16 v)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes16 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest env k) :
    (X86.ptsTo a .full oldBs ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store .w16 addrVar valVar :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w16) hAddr hLen ?_
  rw [hVal, ProofLib.V4.Tactics.val_encodeLE_w16]; exact hCont

public theorem wpOps_store_u32_full {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {oldBs : List (BitVec 8)} {v : BitVec 32}
    {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : oldBs.length = 4)
    (hVal : envGet env valVar = .int .w32 v)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes32 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest env k) :
    (X86.ptsTo a .full oldBs ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store .w32 addrVar valVar :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w32) hAddr hLen ?_
  rw [hVal, ProofLib.V4.Tactics.val_encodeLE_w32]; exact hCont

public theorem wpOps_store_u64_full {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {oldBs : List (BitVec 8)} {v : BitVec 64}
    {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : oldBs.length = 8)
    (hVal : envGet env valVar = .int .w64 v)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest env k) :
    (X86.ptsTo a .full oldBs ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store .w64 addrVar valVar :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w64) hAddr hLen ?_
  rw [hVal, ProofLib.V4.Tactics.val_encodeLE_w64]; exact hCont

public theorem wpOps_store_u8_uninit {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {b : BitVec 8} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w8 b)
    (hCont : (X86.ptsTo a .full [b] ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest env k) :
    (X86.ptsToUninit a 1 ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store .w8 addrVar valVar :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w8) hAddr ?_
  rw [hVal, ProofLib.V4.Tactics.val_encodeLE_w8]; exact hCont

public theorem wpOps_store_u16_uninit {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {v : BitVec 16} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w16 v)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes16 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest env k) :
    (X86.ptsToUninit a 2 ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store .w16 addrVar valVar :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w16) hAddr ?_
  rw [hVal, ProofLib.V4.Tactics.val_encodeLE_w16]; exact hCont

public theorem wpOps_store_u32_uninit {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {v : BitVec 32} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w32 v)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes32 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest env k) :
    (X86.ptsToUninit a 4 ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store .w32 addrVar valVar :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w32) hAddr ?_
  rw [hVal, ProofLib.V4.Tactics.val_encodeLE_w32]; exact hCont

public theorem wpOps_store_u64_uninit {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w64 v)
    (hCont : (X86.ptsTo a .full (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest env k) :
    (X86.ptsToUninit a 8 ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.store .w64 addrVar valVar :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w64) hAddr ?_
  rw [hVal, ProofLib.V4.Tactics.val_encodeLE_w64]; exact hCont

end VerifiedLibraries.MallocngX86
