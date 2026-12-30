/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.RoTables
public import CaseStudies.Ryu.Generated.RyuX86Format64Certs
public import ProofLib.X86.Program.Tiers
import ProofLib.Core.V4.Tactics.ErasedStep
public import CaseStudies.Ryu.Proofs.Shared.Format64.PrettyLemmas

/-!
# Shared V5 Infrastructure for `format64` (`CaseStudies.Ryu.Proofs.X86.Format64.Common`)

Defines the `MidProg` / `X86EnvCtx` / `X86ProgLinked` setup, postcondition, 3-slot stack-alloca
bundle, `.rodata` bundle, and reusable memory load/store/return helpers shared across `Step3`,
`Step4`, `Pretty`, and `Format64`.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86.Format64

open AsmCore AtomSep
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI
open ProofLib.X86.Program ProofLib.X86.Lowering
open CaseStudies.Ryu CaseStudies.Ryu.X86
open CaseStudies.Ryu.Generated.RyuX86Format64Certs
open scoped X86.SepNotation

private theorem bvInsertBits_0_8_and63 (junk : BitVec 64) (k : Nat) (hk : k < 64) :
    bvInsertBits 0 8 junk (BitVec.zeroExtend 64 (BitVec.ofNat 8 k)) &&& 63#64 =
      BitVec.ofNat 64 k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bvInsertBits
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_not, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
  by_cases hi6 : i < 6
  · have h63 : Nat.testBit 63 i = true := by
      have : ∀ j : Fin 6, Nat.testBit 63 j.val = true := by decide
      exact this ⟨i, hi6⟩
    have h255 : Nat.testBit 255 i = true := by
      have : ∀ j : Fin 6, Nat.testBit 255 j.val = true := by decide
      exact this ⟨i, hi6⟩
    have hi8 : i < 8 := by omega
    simp [h63, h255, hi8, hi, show ¬(i < 0) by omega, Nat.sub_zero]
  · have h63 : Nat.testBit 63 i = false := by
      rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hi6]
    have hkBit : Nat.testBit k i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ i)))
    simp [h63, hkBit]

private theorem shift8_bit6_zero (k : Nat) (hk : k < 64) :
    (BitVec.ofNat 8 k &&& 64#8 == 0#8) = true := by
  have : ∀ j : Fin 64, (BitVec.ofNat 8 j.val &&& 64#8 == 0#8) = true := by decide
  exact this ⟨k, hk⟩

private theorem or_eq_add_of_dvd_lt {a b k : Nat} (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) :
    a ||| b = a + b := by
  induction k generalizing a b with
  | zero =>
    have h0 : b = 0 := by omega
    subst h0; simp
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero ha
    rw [h2] at hq
    have ha0 : a % 2 = 0 := by rw [hq, Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
    have ha_div : a / 2 = 2 ^ k * q := by rw [hq, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
    have ha' : (a / 2) % 2 ^ k = 0 := by rw [ha_div, Nat.mul_mod_right]
    have hb' : b / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by rwa [h2] at hb)
    have hrec := ih ha' hb'
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, ha0]
      simp [show (a + b) % 2 = b % 2 by omega]
    | succ j =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        show (a + b) / 2 = a / 2 + b / 2 by omega, ← hrec, Nat.testBit_or]

private theorem shrd_toNat (top mid : BitVec 64) (k : Nat) (hk1 : 0 < k) (hk2 : k < 64) :
    ((mid >>> k) ||| (top <<< (64 - k))).toNat =
      (top.toNat * 2 ^ 64 + mid.toNat) / 2 ^ k % 2 ^ 64 := by
  have hP : 0 < 2 ^ k := Nat.two_pow_pos k
  have hPQ : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hmid : mid.toNat / 2 ^ k < 2 ^ (64 - k) := by
    rw [Nat.div_lt_iff_lt_mul hP, hPQ]; exact mid.isLt
  have hshl : (top <<< (64 - k)).toNat = top.toNat % 2 ^ k * 2 ^ (64 - k) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hPQ, Nat.mul_comm (2 ^ (64 - k)) (2 ^ k),
      Nat.mul_mod_mul_right]
  rw [BitVec.or_comm, BitVec.toNat_or, hshl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    or_eq_add_of_dvd_lt (Nat.mul_mod_left _ _) hmid]
  have hsplit : top.toNat * 2 ^ 64 + mid.toNat =
      mid.toNat + (top.toNat * 2 ^ (64 - k)) * 2 ^ k := by
    rw [Nat.mul_assoc, hPQ, Nat.add_comm]
  rw [hsplit, Nat.add_mul_div_right _ _ hP, ← hPQ, Nat.mod_mul]
  have h1 : (mid.toNat / 2 ^ k + top.toNat * 2 ^ (64 - k)) % 2 ^ (64 - k) =
      mid.toNat / 2 ^ k := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid]
  have h2 : (mid.toNat / 2 ^ k + top.toNat * 2 ^ (64 - k)) / 2 ^ (64 - k) =
      mid.toNat / 2 ^ k / 2 ^ (64 - k) + top.toNat :=
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)
  rw [h1, h2, Nat.div_eq_of_lt hmid, Nat.zero_add, Nat.mul_comm (2 ^ (64 - k)), Nat.add_comm]

public section

abbrev f64Cert : X86AtomCert := rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Cert
abbrev f64Fn : V4Fn := f64Cert.toMidFn.fn
abbrev wmAtomId : AtomSep.ObjLink.AtomId :=
  rNvNtNtCshBn3uuIH8zE_3ryu6pretty8mantissa19write_mantissa_longAtom.id

@[expose] def f64Prog : MidProg := MidProg.empty.add 0 f64Cert.toMidFn

@[expose] def f64Env (pl : LinkPlacement) (ctx : X86.SepProp) [X86.SepPersistent ctx]
    (tls : Option (BitVec 64)) : ProofLib.X86.Program.X86EnvCtx where
  symAddr := fun s =>
    if s = 0 then pl.atomAddr rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Atom.id
    else if s = 1 then pl.atomAddr invPow5SplitAtomId
    else if s = 2 then pl.atomAddr invPow5SplitAtomId + 8#64
    else if s = 3 then pl.atomAddr pow5SplitAtomId
    else if s = 4 then pl.atomAddr pow5SplitAtomId + 8#64
    else if s = 5 then pl.atomAddr wmAtomId
    else if s = 6 then pl.symAddr "memmove"
    else pl.atomAddr digitTableAtomId
  calls := fun s cId sp =>
    cId = ccSysv6 ∧ (
      (s = 5 ∧ ∃ buf bs d off, sp = (writeMantissaLongFnSpec buf bs d off tls).spec) ∨
      (s = 6 ∧ ∃ buf bs dstOff srcOff, sp = (memmoveFnSpec buf bs dstOff srcOff tls).spec))
  callsInd := fun _ _ _ => False
  callConvs := x86CertCallConvTable
  ctx := ctx
  ctxPers := inferInstance
  stackOf := fun s => if s = 0 then 80 else 0
  tls := tls

@[expose] def f64Arch (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp)
    [X86.SepPersistent ctx] (tls : Option (BitVec 64)) : V4Arch X86.SepProp :=
  progArch x86V4Arch .erased f64Prog (f64Env pl ctx tls).toV4 (f64Env pl ctx tls).callCfg
    (fun o _ => runCfg.onExit o)

@[expose] def f64Post (x p : BitVec 64) (ab : AllocaId → BitVec 64) : List Val → X86.SepProp :=
  fun rets =>
    |==> (midAllocaRes x86V4Arch.logic f64Fn.allocas ab ∗
      match rets with
      | [.int .w64 rlen] =>
        ∃ₛ buf1 : List (BitVec 8),
          ⌜buf1.length = ryuBufferBytes ∧ rlen.toNat = (render64 x).length ∧
           rlen.toNat ≤ ryuMaxF64Len ∧ buf1.take rlen.toNat = render64 x⌝ ∗
          X86.ptsTo p .full buf1
      | _ => ⌜False⌝)

@[expose] def f64Wp (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp)
    [X86.SepPersistent ctx] (tls : Option (BitVec 64)) (x p : BitVec 64)
    (ab : AllocaId → BitVec 64) (blk : BlockId) (args : List Val) : X86.SepProp :=
  wpBlockTerm (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4
    (f64Env pl ctx tls).callCfg f64Fn ab (f64Post x p ab) (f64Post x p ab)
    (fun o _ => runCfg.onExit o) blk args

/-- Three 8-byte initialized slots of `format64`'s 24-byte stack frame:
    `[ab 0] = m2`, `[ab 0 + 8] = p`, `[ab 0 + 16] = signIdx`. -/
@[expose] def f64Stack3 (ab : AllocaId → BitVec 64) (m2 p signIdx : BitVec 64) : X86.SepProp :=
  X86.ptsTo (ab 0) .full (AsmCore.leBytes64 m2) ∗
  X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 p) ∗
  X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 signIdx)

/-- Persistent `.rodata` tables read by `format64`. -/
@[expose] def f64Ro (pl : LinkPlacement) : X86.SepProp :=
  X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
  X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
  X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes

instance instSepPersistentF64Ro (pl : LinkPlacement) : X86.SepPersistent (f64Ro pl) := by
  unfold f64Ro; infer_instance

theorem f64Ro_of_atoms {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    (hInv : ctx ⊢ RODataAtomLoaded invPow5SplitAtom pl)
    (hPow : ctx ⊢ RODataAtomLoaded pow5SplitAtom pl)
    (hDig : ctx ⊢ RODataAtomLoaded digitTableAtom pl) :
    ctx ⊢ f64Ro pl := by
  unfold f64Ro
  have h1 := X86.Entails.trans hInv (ro_inv_pow5_split_loaded pl)
  have h2 := X86.Entails.trans hPow (ro_pow5_split_loaded pl)
  have h3 := X86.Entails.trans hDig (ro_digit_table_loaded pl)
  rw [X86.pers_dup ctx]
  refine X86.sepConj_mono h1 ?_
  rw [X86.pers_dup ctx]
  exact X86.sepConj_mono h2 h3

theorem f64Linked {runCfg : X86.RunCfg} {tls : Option (BitVec 64)} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hMemmoveDef : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hMemmoveGot : ctx ⊢ X86.ptsTo (pl.gotSlot (.sym "memmove" false)) .discarded
      (AsmCore.leBytes64 (pl.symAddr "memmove")))
    (hMemmove : ∀ buf bs dstOff srcOff,
      FnSpecAt runCfg (pl.symAddr "memmove") ctx (memmoveFnSpec buf bs dstOff srcOff tls))
    (hWm : ∀ buf bs d off,
      FnSpecAt runCfg (pl.atomAddr wmAtomId) ctx (writeMantissaLongFnSpec buf bs d off tls)) :
    X86ProgLinked runCfg .erased f64Prog (f64Env pl ctx tls) := by
  refine x86ProgLinked_single (fun s cId c sp hCall hLk => ?_) lookup_cert_sysvFloat1Cc
    (fun envCtx hSym _ hCal => ?_)
  · rcases hCall with ⟨rfl, hB⟩
    rw [show (f64Env pl ctx tls).callConvs = x86CertCallConvTable from rfl,
      lookup_cert_sysv6Cc] at hLk
    cases hLk
    rcases hB with ⟨rfl, buf, bs, d, off, rfl⟩ | ⟨rfl, buf, bs, dstOff, srcOff, rfl⟩
    · exact hWm buf bs d off
    · exact hMemmove buf bs dstOff srcOff
  · refine rNvNtCshBn3uuIH8zE_3ryu6pretty8format64LowerCert
      (calleeStack := (f64Env pl ctx tls).stackOf)
      { codeLoaded := hCode
        noExtern := hNoExt
        calleeAddrs := fun c hc => by
          simp only [rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Cert, List.mem_cons, List.not_mem_nil,
            or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl
          · exact ⟨rfl, by rw [hSym]; simp [f64Env]; rfl⟩
          · exact ⟨rfl, by rw [hSym]; simp [f64Env]; rfl⟩
          · exact ⟨hMemmoveDef, by rw [hSym]; simp [f64Env]; rfl⟩
          · exact ⟨rfl, by rw [hSym]; simp [f64Env]; rfl⟩
          · exact ⟨rfl, by rw [hSym]; simp [f64Env]; rfl⟩
        calleeSound := fun c _ cc' sp hLk hCall => by
          rw [hSym]; exact hCal c.symId c.ccId cc' sp hLk hCall
        calleeGotSlots := fun c hc hGot => by
          simp only [rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Cert, List.mem_cons, List.not_mem_nil,
            or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> try (simp at hGot)
          rw [hSym]; exact hMemmoveGot
        calleeStacks := fun c hc => by
          simp only [rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Cert, List.mem_cons, List.not_mem_nil,
            or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl <;>
            simp [f64Env, rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Cert]
        dataRefAddrs := fun d hd => by
          simp only [rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Cert, List.mem_cons, List.not_mem_nil,
            or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨rfl, by rw [hSym]; simp [f64Env, X86DataRefSite.effAddend]⟩
        dataRefGotSlots := fun d hd hGot => by
          simp only [rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Cert, List.mem_cons, List.not_mem_nil,
            or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hGot
        callIndSound := fun h => by
          simp [rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Cert] at h
        switchTables := fun _ h => by
          simp [rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Cert] at h }

theorem f64Alloca_split3 (ab : AllocaId → BitVec 64) :
    X86.ptsToUninit (ab 0) 24 =
      (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 8 ∗
        X86.ptsToUninit (ab 0 + 16#64) 8) := by
  have h1 : X86.ptsToUninit (ab 0) (8 + 16) =
      (X86.ptsToUninit (ab 0) 8 ∗ X86.ptsToUninit (ab 0 + 8#64) 16) :=
    X86.ptsToUninit_add (by decide)
  have h2 : X86.ptsToUninit (ab 0 + 8#64) (8 + 8) =
      (X86.ptsToUninit (ab 0 + 8#64) 8 ∗ X86.ptsToUninit (ab 0 + 8#64 + 8#64) 8) :=
    X86.ptsToUninit_add (by decide)
  have h16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [show (24 : Nat) = 8 + 16 from rfl, h1, show (16 : Nat) = 8 + 8 from rfl, h2, h16]

theorem f64Stack3_reclaim (ab : AllocaId → BitVec 64) (m2 p signIdx : BitVec 64)
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64) :
    f64Stack3 ab m2 p signIdx ⊢ |==> midAllocaRes x86V4Arch.logic f64Fn.allocas ab := by
  unfold f64Stack3
  change _ ⊢ |==> (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24 ∗ X86.emp)
  have hLen8 : ∀ v : BitVec 64, (AsmCore.leBytes64 v).length = 8 := fun _ => rfl
  have h0 : X86.ptsTo (ab 0) .full (AsmCore.leBytes64 m2) ⊢ |==> X86.ptsToUninit (ab 0) 8 := by
    simpa [hLen8] using X86.ptsTo_to_uninit (addr := ab 0) (bs := AsmCore.leBytes64 m2)
  have h1 : X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 p) ⊢ |==> X86.ptsToUninit (ab 0 + 8#64) 8 := by
    simpa [hLen8] using X86.ptsTo_to_uninit (addr := ab 0 + 8#64) (bs := AsmCore.leBytes64 p)
  have h2 : X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 signIdx) ⊢ |==> X86.ptsToUninit (ab 0 + 16#64) 8 := by
    simpa [hLen8] using X86.ptsTo_to_uninit (addr := ab 0 + 16#64) (bs := AsmCore.leBytes64 signIdx)
  refine X86.Entails.trans (X86.sepConj_mono h0 (X86.sepConj_mono h1 h2)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_sepConj _ _)) ?_
  refine X86.Entails.trans (X86.bupd_sepConj _ _) ?_
  refine X86.bupd_mono ?_
  rw [← f64Alloca_split3]
  exact X86.Entails.trans (X86.pure_sepConj_intro_left hBound X86.Entails.rfl) (by sep_perm)

theorem f64Alloca_reclaim_uninit (ab : AllocaId → BitVec 64)
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64) :
    X86.ptsToUninit (ab 0) 24 ⊢ |==> midAllocaRes x86V4Arch.logic f64Fn.allocas ab := by
  change X86.ptsToUninit (ab 0) 24 ⊢
    |==> (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 24 ∗ X86.emp)
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  exact X86.Entails.trans (X86.pure_sepConj_intro_left hBound X86.Entails.rfl) (by sep_perm)

/-- Close block `84` (`Term.ret [0]`) from `f64Stack3` + buffer + postcondition facts. -/
theorem f64_ret84 {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {m2 signIdx rlen : BitVec 64} {buf1 : List (BitVec 8)}
    {F : X86.SepProp}
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hLen : buf1.length = ryuBufferBytes)
    (hRLen : rlen.toNat = (render64 x).length)
    (hRMax : rlen.toNat ≤ ryuMaxF64Len)
    (hTake : buf1.take rlen.toNat = render64 x) :
    (f64Stack3 ab m2 p signIdx ∗ X86.ptsTo p .full buf1 ∗ F) ⊢
      f64Wp runCfg pl ctx tls x p ab 84 [.int .w64 rlen] := by
  unfold f64Wp
  prog_steps
  dsimp only [f64Post]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (f64Stack3 ab m2 p signIdx ∗ X86.ptsTo p .full buf1)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (f64Stack3_reclaim ab m2 p signIdx hBound)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ buf1)
  exact X86.pure_sepConj_intro_left ⟨hLen, hRLen, hRMax, hTake⟩ X86.Entails.rfl

theorem f64_symAddr_1 (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp)
    [X86.SepPersistent ctx] (tls : Option (BitVec 64)) :
    (f64Arch runCfg pl ctx tls).symAddr (f64Env pl ctx tls).toV4 1 =
      pl.atomAddr invPow5SplitAtomId := rfl

theorem f64_symAddr_2 (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp)
    [X86.SepPersistent ctx] (tls : Option (BitVec 64)) :
    (f64Arch runCfg pl ctx tls).symAddr (f64Env pl ctx tls).toV4 2 =
      pl.atomAddr invPow5SplitAtomId + 8#64 := rfl

theorem f64_symAddr_3 (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp)
    [X86.SepPersistent ctx] (tls : Option (BitVec 64)) :
    (f64Arch runCfg pl ctx tls).symAddr (f64Env pl ctx tls).toV4 3 =
      pl.atomAddr pow5SplitAtomId := rfl

theorem f64_symAddr_4 (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp)
    [X86.SepPersistent ctx] (tls : Option (BitVec 64)) :
    (f64Arch runCfg pl ctx tls).symAddr (f64Env pl ctx tls).toV4 4 =
      pl.atomAddr pow5SplitAtomId + 8#64 := rfl

theorem f64_symAddr_7 (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp)
    [X86.SepPersistent ctx] (tls : Option (BitVec 64)) :
    (f64Arch runCfg pl ctx tls).symAddr (f64Env pl ctx tls).toV4 7 =
      pl.atomAddr digitTableAtomId := rfl

/-! ## Generic Load/Store Slice Helpers -/

theorem decodeLE_w64_slice {bs : List (BitVec 8)} {off : Nat} (hBnd : off + 8 ≤ bs.length) :
    Val.decodeLE .w64 ((bs.drop off).take 8) = .int .w64 (AsmCore.word64OfBytesLE bs off) := by
  have h1 : (bs.drop off).take 8 = AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs off) :=
    (AtomSep.Pure.leBytes64_word64OfBytesLE hBnd).symm
  rw [h1, val_decodeLE_w64]

theorem decodeLE_w16_slice {bs : List (BitVec 8)} {off : Nat} (hBnd : off + 2 ≤ bs.length) :
    Val.decodeLE .w16 ((bs.drop off).take 2) = .int .w16 (AsmCore.word16OfBytesLE bs off) := by
  have h1 : (bs.drop off).take 2 = AsmCore.leBytes16 (AsmCore.word16OfBytesLE bs off) := by
    have h0 : off < bs.length := by omega
    have h1' : off + 1 < bs.length := by omega
    have hd : (bs.drop off).take 2 = [bs[off], bs[off + 1]] := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        simp only [List.getElem_take, List.getElem_drop]
        match j with
        | 0 => simp
        | 1 => simp
        | _ + 2 => simp only [List.length_cons, List.length_nil] at hj2; omega
    rw [hd]
    unfold AsmCore.leBytes16 AsmCore.word16OfBytesLE
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
      List.getElem?_eq_getElem h1', Option.getD_some]
    congr 1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
      simp [hi]
    · congr 1
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi, show ¬(8 + i < 8) by omega]
  rw [h1, val_decodeLE_w16]

/-- Load a 64-bit word from a slice `ptsTo base dq bs` at offset `off`, yielding `.int .w64 (word64OfBytesLE bs off)`. -/
theorem f64_load_u64_slice {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {ab : AllocaId → BitVec 64}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + 8 ≤ bs.length)
    (hCont : (X86.ptsTo base dq bs ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4 (f64Env pl ctx tls).callCfg
        ab (fun o _ => runCfg.onExit o) rest (.int .w64 (AsmCore.word64OfBytesLE bs off) :: env) k) :
    (X86.ptsTo base dq bs ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4 (f64Env pl ctx tls).callCfg
        ab (fun o _ => runCfg.onExit o) (.load .w64 addrVar :: rest) env k := by
  refine ProofLib.Core.V5.wpOps_load_slice_erased (A := f64Arch runCfg pl ctx tls) (w := .w64)
    (base := base) (dq := dq) (bs := bs) (off := off) (F := F) hAddr hBnd ?_
  rw [decodeLE_w64_slice hBnd]; exact hCont

/-- Load a 64-bit word from an exact 8-byte stack slot `ptsTo addr .full (leBytes64 v)`. -/
theorem f64_load_slot64 {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {ab : AllocaId → BitVec 64}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {addr v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (X86.ptsTo addr .full (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4 (f64Env pl ctx tls).callCfg
        ab (fun o _ => runCfg.onExit o) rest (.int .w64 v :: env) k) :
    (X86.ptsTo addr .full (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4 (f64Env pl ctx tls).callCfg
        ab (fun o _ => runCfg.onExit o) (.load .w64 addrVar :: rest) env k := by
  refine ProofLib.Core.V5.wpOps_load_slice_erased (A := f64Arch runCfg pl ctx tls) (w := .w64)
    (base := addr) (dq := .full) (bs := AsmCore.leBytes64 v) (off := 0) (F := F)
    (by simpa using hAddr) (by change 0 + 8 ≤ 8; omega) ?_
  have hTake : ((AsmCore.leBytes64 v).drop 0).take 8 = AsmCore.leBytes64 v := by
    rw [List.drop_zero, List.take_of_length_le (by change 8 ≤ 8; omega)]
  rw [hTake, val_decodeLE_w64]; exact hCont

/-- Load a 16-bit word from a slice `ptsTo base dq bs` at offset `off`, yielding `.int .w16 (word16OfBytesLE bs off)`. -/
theorem f64_load_u16_slice {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {ab : AllocaId → BitVec 64}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + 2 ≤ bs.length)
    (hCont : (X86.ptsTo base dq bs ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4 (f64Env pl ctx tls).callCfg
        ab (fun o _ => runCfg.onExit o) rest (.int .w16 (AsmCore.word16OfBytesLE bs off) :: env) k) :
    (X86.ptsTo base dq bs ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4 (f64Env pl ctx tls).callCfg
        ab (fun o _ => runCfg.onExit o) (.load .w16 addrVar :: rest) env k := by
  refine ProofLib.Core.V5.wpOps_load_slice_erased (A := f64Arch runCfg pl ctx tls) (w := .w16)
    (base := base) (dq := dq) (bs := bs) (off := off) (F := F) hAddr hBnd ?_
  rw [decodeLE_w16_slice hBnd]; exact hCont

/-- Store `w` bytes into `ptsTo base .full bs` at `off`, rewritten as `AtomSep.Pure.writeSlice`. -/
theorem f64_store_writeSlice {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {ab : AllocaId → BitVec 64}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {bs src : List (BitVec 8)} {off : Nat} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hVal : Val.encodeLE w (envGet env valVar) = src)
    (hBnd : off + w.bytes ≤ bs.length)
    (hCont : (X86.ptsTo base .full (AtomSep.Pure.writeSlice bs off src) ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4 (f64Env pl ctx tls).callCfg
        ab (fun o _ => runCfg.onExit o) rest env k) :
    (X86.ptsTo base .full bs ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4 (f64Env pl ctx tls).callCfg
        ab (fun o _ => runCfg.onExit o) (.store w addrVar valVar :: rest) env k := by
  refine wpOps_store_slice_erased (A := f64Arch runCfg pl ctx tls) (w := w) (base := base)
    (bs := bs) (idx := off) (F := F) hAddr hBnd ?_
  have hLen : src.length = w.bytes := by rw [← hVal]; exact Val.encodeLE_length w _
  rw [hVal]
  change (X86.ptsTo base .full (bs.take off ++ src ++ bs.drop (off + w.bytes)) ∗ F) ⊢ _
  rw [AtomSep.Pure.writeSlice, hLen] at hCont
  exact hCont

/-- Store a 64-bit word into an uninitialized 8-byte stack slot. -/
theorem f64_store_uninit64 {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {ab : AllocaId → BitVec 64}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {addr v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : Val.encodeLE .w64 (envGet env valVar) = AsmCore.leBytes64 v)
    (hCont : (X86.ptsTo addr .full (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4 (f64Env pl ctx tls).callCfg
        ab (fun o _ => runCfg.onExit o) rest env k) :
    (X86.ptsToUninit addr 8 ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4 (f64Env pl ctx tls).callCfg
        ab (fun o _ => runCfg.onExit o) (.store .w64 addrVar valVar :: rest) env k := by
  refine wpOps_store_uninit_erased (A := f64Arch runCfg pl ctx tls) (w := .w64)
    (a := addr) (F := F) hAddr ?_
  rw [hVal]; exact hCont

/-- Load the low byte (`off = 0`) of an 8-byte stack slot `ptsTo addr .full (leBytes64 v)` as `v.truncate 8`. -/
theorem f64_load_slot64_u8 {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {ab : AllocaId → BitVec 64}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {addr v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (X86.ptsTo addr .full (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4 (f64Env pl ctx tls).callCfg
        ab (fun o _ => runCfg.onExit o) rest (.int .w8 (v.truncate 8) :: env) k) :
    (X86.ptsTo addr .full (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4 (f64Env pl ctx tls).callCfg
        ab (fun o _ => runCfg.onExit o) (.load .w8 addrVar :: rest) env k := by
  refine ProofLib.Core.V5.wpOps_load_slice_u8_erased (A := f64Arch runCfg pl ctx tls)
    (base := addr) (dq := .full) (bs := AsmCore.leBytes64 v) (off := 0) (F := F)
    (by simpa using hAddr) (by change 0 < 8; omega) ?_
  have hByte0 : (AsmCore.leBytes64 v)[0]'(by change 0 < 8; omega) = v.truncate 8 := by
    unfold AsmCore.leBytes64
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  rw [hByte0]; exact hCont

theorem f64_focus_buf {R S B G : X86.SepProp} (h : (B ∗ (R ∗ S)) ⊢ G) :
    (R ∗ S ∗ B) ⊢ G :=
  X86.Entails.trans (by sep_perm) h

theorem f64_rw_buf {p : BitVec 64} {bs1 bs2 : List (BitVec 8)} {F G : X86.SepProp}
    (h : bs1 = bs2) (hG : (X86.ptsTo p .full bs2 ∗ F) ⊢ G) :
    (X86.ptsTo p .full bs1 ∗ F) ⊢ G := by
  subst h; exact hG

theorem write_append0 (bs s1 s2 : List (BitVec 8))
    (h : s1.length + s2.length ≤ bs.length) :
    AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs 0 s1) s1.length s2 =
      AtomSep.Pure.writeSlice bs 0 (s1 ++ s2) := by
  simpa only [Nat.zero_add] using CaseStudies.Ryu.Format64Pretty.write_append bs s1 s2 0 (by omega)

theorem getD_at {xs : List (BitVec 8)} {i : Nat} (hi : i < xs.length) :
    xs.getD i 0#8 = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Close `blk 84` from `ptsTo p .full (writeSlice buf0 0 (render64 x))`. -/
theorem f64_ret84_buf {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {m2 : Nat} {sign : Bool} {buf0 : List (BitVec 8)}
    {rlen : BitVec 64}
    (hBound : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hBufLen : buf0.length = CaseStudies.Ryu.ryuBufferBytes)
    (hLenLe : (CaseStudies.Ryu.render64 x).length ≤ 24)
    (hRLen : rlen = BitVec.ofNat 64 (CaseStudies.Ryu.render64 x).length) :
    (X86.ptsTo p .full (AtomSep.Pure.writeSlice buf0 0 (CaseStudies.Ryu.render64 x)) ∗
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat))) ⊢
      f64Wp runCfg pl ctx tls x p ab 84 [.int .w64 rlen] := by
  have hBuf24 : CaseStudies.Ryu.ryuBufferBytes = 24 := rfl
  have hMax24 : CaseStudies.Ryu.ryuMaxF64Len = 24 := rfl
  have hToNat : rlen.toNat = (CaseStudies.Ryu.render64 x).length := by
    rw [hRLen, BitVec.toNat_ofNat]; omega
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗
      X86.ptsTo p .full (AtomSep.Pure.writeSlice buf0 0 (CaseStudies.Ryu.render64 x)) ∗ f64Ro pl)) ?_
  refine f64_ret84 hBound (by rw [AtomSep.Pure.writeSlice_length (by omega), hBufLen]) hToNat (by omega) ?_
  rw [hToNat]
  simpa only [Nat.zero_add, List.take_zero, List.nil_append] using
    CaseStudies.Ryu.Format64Pretty.take_write buf0 (CaseStudies.Ryu.render64 x) 0 (by omega)

/-- Call `write_mantissa_long` (`sym 5`, `ccSysv6`) in `format64`. -/
theorem f64_call_wm {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {ab : AllocaId → BitVec 64}
    {args : List VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {p : BitVec 64} {bs : List (BitVec 8)} {d off : Nat} {a2 a3 a4 a5 : Val} {F : X86.SepProp}
    (hArgs : envGetList env args =
      [.int .w64 (BitVec.ofNat 64 d),
       .int .w64 (p + BitVec.ofNat 64 (off + CaseStudies.Ryu.decimalLength d)),
       a2, a3, a4, a5])
    (hd : d < 10 ^ 17)
    (hBnd : off + CaseStudies.Ryu.decimalLength d ≤ bs.length)
    (hP : p.toNat + bs.length ≤ 2 ^ 64)
    (hCont : ∀ ret0 : Val,
      (X86.ptsTo p .full (AtomSep.Pure.writeSlice bs off (CaseStudies.Ryu.Format64Pretty.digitsOf d)) ∗ F) ⊢
        wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4
          (f64Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o) rest (ret0 :: env) k) :
    (X86.ptsTo p .full bs ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4
        (f64Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o)
        (.call 5 ccSysv6 args :: rest) env k := by
  refine wpProgOps_call_ext (A := x86V4Arch) (ext := (f64Env pl ctx tls).toV4) (P := f64Prog)
    (sym := 5) (cc := ccSysv6) (spec := (writeMantissaLongFnSpec p bs d off tls).spec) (F := F)
    (by simp [f64Prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
    ⟨rfl, Or.inl ⟨rfl, p, bs, d, off, rfl⟩⟩ ?_ (fun rets => ?_)
  · change _ ⊢ (_ ∗ F)
    dsimp only [writeMantissaLongFnSpec, writeMantissaLongSpec]
    rw [hArgs]
    exact X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨rfl, rfl, hd, hBnd, hP⟩ X86.Entails.rfl)
  · dsimp only [writeMantissaLongFnSpec, writeMantissaLongSpec]
    cases rets with
    | nil =>
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_elim_left _ _)) ?_
      exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim (by simp))
    | cons r0 rs =>
      cases rs with
      | cons _ _ =>
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_elim_left _ _)) ?_
        exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim (by simp))
      | nil =>
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_elim_right _ _)) ?_
        have hEq : [r0].reverse ++ env = r0 :: env := rfl
        rw [hEq]
        exact hCont r0

/-- Call `memmove` (`sym 6`, `ccSysv6`) in `format64`. -/
theorem f64_call_memmove {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {ab : AllocaId → BitVec 64}
    {args : List VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {p cnt : BitVec 64} {bs : List (BitVec 8)} {dstOff srcOff : Nat} {a3 a4 a5 : Val} {F : X86.SepProp}
    (hArgs : envGetList env args =
      [.int .w64 (p + BitVec.ofNat 64 dstOff), .int .w64 (p + BitVec.ofNat 64 srcOff),
       .int .w64 cnt, a3, a4, a5])
    (hDst : dstOff + cnt.toNat ≤ bs.length)
    (hSrc : srcOff + cnt.toNat ≤ bs.length)
    (hP : p.toNat + bs.length ≤ 2 ^ 64)
    (hCont : (X86.ptsTo p .full (CaseStudies.Ryu.listMove bs dstOff srcOff cnt.toNat) ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4
        (f64Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o)
        rest (.int .w64 (p + BitVec.ofNat 64 dstOff) :: env) k) :
    (X86.ptsTo p .full bs ∗ F) ⊢
      wpOps (f64Arch runCfg pl ctx tls) .erased (f64Env pl ctx tls).toV4
        (f64Env pl ctx tls).callCfg ab (fun o _ => runCfg.onExit o)
        (.call 6 ccSysv6 args :: rest) env k := by
  refine wpProgOps_call_ext (A := x86V4Arch) (ext := (f64Env pl ctx tls).toV4) (P := f64Prog)
    (sym := 6) (cc := ccSysv6) (spec := (memmoveFnSpec p bs dstOff srcOff tls).spec) (F := F)
    (by simp [f64Prog, MidProg.lookup_add_ne, MidProg.lookup_empty])
    ⟨rfl, Or.inr ⟨rfl, p, bs, dstOff, srcOff, rfl⟩⟩ ?_ (fun rets => ?_)
  · change _ ⊢ (_ ∗ F)
    dsimp only [memmoveFnSpec, memmoveSpec]
    rw [hArgs]
    exact X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left ⟨rfl, rfl, hDst, hSrc, hP⟩ X86.Entails.rfl)
  · dsimp only [memmoveFnSpec, memmoveSpec]
    rw [hArgs]
    dsimp only
    change ((⌜rets = [.int .w64 (p + BitVec.ofNat 64 dstOff)]⌝ ∗
      X86.ptsTo p .full (CaseStudies.Ryu.listMove bs dstOff srcOff cnt.toNat)) ∗ F) ⊢ _
    rw [X86.sepConj_assoc]
    refine X86.pure_sepConj_elim_left fun hEq => ?_
    subst hEq
    have hRev : [.int .w64 (p + BitVec.ofNat 64 dstOff)].reverse ++ env =
        .int .w64 (p + BitVec.ofNat 64 dstOff) :: env := rfl
    rw [hRev]
    exact hCont

/-! ## Shared Step 3 / Step 4 Bit-Vector & `mul_shift_64` Helpers -/

theorem bvInsertBits_0_8_truncate8_pub (junk v : BitVec 64) :
    (bvInsertBits 0 8 junk v).truncate 8 = v.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bvInsertBits
  have h255 : Nat.testBit 255 i = true := by
    have : ∀ j : Fin 8, Nat.testBit 255 j.val = true := by decide
    exact this ⟨i, hi⟩
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  simp [hi, h255, show i < 64 by omega, show ¬(i < 0) by omega]

/-- Single x86-64 `mul_shift_64` lane (`mul` + `mul` + `add`/`adc` + `shrd`) for `64 ≤ j < 128`. -/
theorem x86_mulShift64_lane_pub (u junk : BitVec 64) (m lo hi j : Nat)
    (hm : u.toNat = m) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64)
    (hj1 : 64 ≤ j) (hj2 : j < 128) :
    (if ((BitVec.ofNat 8 (j - 64) &&& 64#8) == 0#8) = true then
      if ((bvInsertBits 0 8 junk (BitVec.zeroExtend 64 (BitVec.ofNat 8 (j - 64))) &&& 63#64) == 0#64) = true then
        BitVec.ofNat 64 hi * u + BitVec.ofNat 64 ((BitVec.ofNat 64 lo).toNat * u.toNat / 2 ^ 64)
      else
        (BitVec.ofNat 64 hi * u + BitVec.ofNat 64 ((BitVec.ofNat 64 lo).toNat * u.toNat / 2 ^ 64)) >>>
            ((bvInsertBits 0 8 junk (BitVec.zeroExtend 64 (BitVec.ofNat 8 (j - 64))) &&& 63#64).toNat % 64) |||
          evalAdc W.w64 (BitVec.ofNat 64 ((BitVec.ofNat 64 hi).toNat * u.toNat / 2 ^ 64)) 0#64
              (evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 hi * u)
                (BitVec.ofNat 64 ((BitVec.ofNat 64 lo).toNat * u.toNat / 2 ^ 64))) <<<
            ((64#64 - (bvInsertBits 0 8 junk (BitVec.zeroExtend 64 (BitVec.ofNat 8 (j - 64))) &&& 63#64)).toNat % 64)
    else
      evalAdc W.w64 (BitVec.ofNat 64 ((BitVec.ofNat 64 hi).toNat * u.toNat / 2 ^ 64)) 0#64
          (evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 hi * u)
            (BitVec.ofNat 64 ((BitVec.ofNat 64 lo).toNat * u.toNat / 2 ^ 64))) >>>
        ((bvInsertBits 0 8 junk (BitVec.zeroExtend 64 (BitVec.ofNat 8 (j - 64)))).toNat % 64)) =
    BitVec.ofNat 64 (mulShift64 m (lo, hi) j) := by
  subst hm
  have hk : j - 64 < 64 := by omega
  rw [shift8_bit6_zero (j - 64) hk]; simp only [↓reduceIte]; rw [bvInsertBits_0_8_and63 junk (j - 64) hk]
  have hLoN : (BitVec.ofNat 64 lo).toNat = lo := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo]
  have hHiN : (BitVec.ofNat 64 hi).toNat = hi := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi]
  have hKN : (BitVec.ofNat 64 (j - 64)).toNat = j - 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hMulLo : lo * u.toNat / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)]
    exact Nat.mul_lt_mul'' hlo u.isLt
  have hMulHi : hi * u.toNat / 2 ^ 64 + 1 < 2 ^ 64 := by
    have : hi * u.toNat < (2 ^ 64 - 1) * 2 ^ 64 :=
      Nat.mul_lt_mul_of_le_of_lt (by omega) u.isLt (by decide)
    have : hi * u.toNat / 2 ^ 64 < 2 ^ 64 - 1 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)]; exact this
    omega
  rw [hLoN, hHiN]
  have hA : (BitVec.ofNat 64 hi * u).toNat = hi * u.toNat % 2 ^ 64 := by
    rw [BitVec.toNat_mul, hHiN]
  have hB : (BitVec.ofNat 64 (lo * u.toNat / 2 ^ 64)).toNat = lo * u.toNat / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMulLo]
  have hH : (BitVec.ofNat 64 (hi * u.toNat / 2 ^ 64)).toNat = hi * u.toNat / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdm := Nat.div_add_mod (hi * u.toNat) (2 ^ 64)
  by_cases hk0 : j - 64 = 0
  · simp only [hk0, beq_self_eq_true, ↓reduceIte, mulShift64, Nat.pow_zero, Nat.div_one]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hA, hB, BitVec.toNat_ofNat, Nat.mod_mod]
    have hEq : (hi * u.toNat % 2 ^ 64 + lo * u.toNat / 2 ^ 64) % 2 ^ 64 =
        (u.toNat * lo / 2 ^ 64 + u.toNat * hi) % 2 ^ 64 := by
      rw [Nat.mul_comm u.toNat lo, Nat.mul_comm u.toNat hi, Nat.add_comm]
      have h1 : hi * u.toNat = (hi * u.toNat / 2 ^ 64) * 2 ^ 64 + hi * u.toNat % 2 ^ 64 := by omega
      conv => rhs; rw [h1]
      rw [Nat.add_comm ((hi * u.toNat / 2 ^ 64) * 2 ^ 64), ← Nat.add_assoc,
        Nat.add_mul_mod_self_right]
    exact hEq
  · have hNe : (BitVec.ofNat 64 (j - 64) == 0#64) = false := by
      simp only [Bool.eq_false_iff]
      intro h; have h1 := congrArg BitVec.toNat (eq_of_beq h); rw [hKN] at h1; exact hk0 h1
    rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hKMod : (BitVec.ofNat 64 (j - 64)).toNat % 64 = j - 64 := by rw [hKN]; omega
    have hSubK : (64#64 - BitVec.ofNat 64 (j - 64)).toNat % 64 = 64 - (j - 64) := by
      rw [BitVec.toNat_sub, hKN, show (64#64).toNat = 64 from rfl]; omega
    rw [hKMod, hSubK]
    apply BitVec.eq_of_toNat_eq
    rw [shrd_toNat _ _ (j - 64) (by omega) hk, BitVec.toNat_ofNat, mulShift64, Nat.mod_mod]
    have hCarry : (evalAdc W.w64 (BitVec.ofNat 64 (hi * u.toNat / 2 ^ 64)) 0#64
        (evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 hi * u)
          (BitVec.ofNat 64 (lo * u.toNat / 2 ^ 64)))).toNat * 2 ^ 64 +
        (BitVec.ofNat 64 hi * u + BitVec.ofNat 64 (lo * u.toNat / 2 ^ 64)).toNat =
        lo * u.toNat / 2 ^ 64 + hi * u.toNat := by
      unfold evalAdc evalOvfPred
      simp only [W.bits, BitVec.add_zero, hA, hB, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : hi * u.toNat / 2 ^ 64 < 2 ^ 64)]
      by_cases hov : 2 ^ 64 ≤ hi * u.toNat % 2 ^ 64 + lo * u.toNat / 2 ^ 64
      · simp only [hov, decide_true, ↓reduceIte, Nat.mod_eq_of_lt hMulHi]
        omega
      · simp only [hov, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
    rw [hCarry, Nat.mul_comm u.toNat lo, Nat.mul_comm u.toNat hi]

theorem u32_cmp_ge_ofNat (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    evalCmpPred (L2.cmpPredInvert CmpPred.ult) W.w32 (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) =
      decide (b ≤ a) := by
  simp only [L2.cmpPredInvert, evalCmpPred, BitVec.ule, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem u8_and1_eq0_iff (m2 : Nat) :
    evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w8 (BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8) 0#8 =
      decide (m2 % 2 ≠ 0) := by
  simp only [L2.cmpPredInvert, evalCmpPred]
  have hAnd : (BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8).toNat = m2 % 2 := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 64),
      BitVec.toNat_and, BitVec.toNat_ofNat, show (1 : Nat) % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]
    omega
  by_cases h : m2 % 2 = 0
  · have hz : BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8 = 0#8 :=
      BitVec.eq_of_toNat_eq (by rw [hAnd, h]; rfl)
    rw [hz]; simp [h]
  · have hnz : BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8 ≠ 0#8 := fun heq =>
      h (by have := congrArg BitVec.toNat heq; rw [hAnd] at this; exact this)
    have hne : (BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8 != 0#8) = true :=
      bne_iff_ne.mpr hnz
    rw [hne]; simp [h]

end

end CaseStudies.Ryu.X86.Format64
