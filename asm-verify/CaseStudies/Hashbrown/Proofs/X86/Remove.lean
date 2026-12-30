/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.MapSpecs
import CaseStudies.Hashbrown.Generated.X86.HbGetRemoveCerts
import CaseStudies.Hashbrown.Proofs.X86.Erase16
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Machine-Code Proof of `hashbrown_remove` (x86-64 SSE2 16-Byte Groups)

Proves `hbRemove_fnSpecAt` directly over the kernel-verified `hashbrown_removeCert`
(`HbGetRemoveCerts`):
- Unallocated map (`entries = []`): probes persistent 16-byte `TAG_EMPTY` static control group,
  immediately terminates with `(rax = 0, _)`.
- Allocated map: runs SSE2 16-byte group probe + 16-bit `tzcnt`/`blsr` inner loop; on key hit,
  executes Block 7's `bsr16 + xor 0xf + ctz32 (eMaskAt | 0x10000)` empty-window check, writes
  `TAG_EMPTY` (incrementing `growthLeft`) or `TAG_DELETED` to both primary and mirror control
  bytes, decrements `items`, loads old value `v'`, and returns `(1, v')`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbGetRemoveCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

private theorem bvInsertBits_0_8_trunc (base val : BitVec 64) :
    (bvInsertBits 0 8 base val).truncate 8 = val.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hMask : (255#8)[i] = true := by revert i hi; decide
  simp [bvInsertBits, BitVec.truncate, hi, hMask]

private theorem u64_add_one_toNat {x : BitVec 64} (hLt : x.toNat + 1 < 2 ^ 30) :
    (x + 1#64).toNat = x.toNat + 1 := by
  have h30_64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem u64_sub_one_toNat {x : BitVec 64} (hPos : 1 ≤ x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  have hLt := x.isLt
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_sub, h1]
  have hEq : 2 ^ 64 - 1 + x.toNat = (x.toNat - 1) + 2 ^ 64 := by omega
  rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem wpOps_pure_step {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {op : CorePureOp} {args : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {P : Prop_}
    (h : A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit rest
      (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) op (envGetList env args) :: env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.pure op args :: rest) env k) := by
  rw [wpOps, wpOp_pure_erased_eq]; exact h

private theorem evalRmwVal_add_w64 (a b : BitVec 64) :
    evalRmwVal .add .w64 (.int .w64 a) (.int .w64 b) = .int .w64 (a + b) := rfl

private theorem evalRmwVal_sub_w64 (a b : BitVec 64) :
    evalRmwVal .sub .w64 (.int .w64 a) (.int .w64 b) = .int .w64 (a - b) := rfl

private theorem replicate16_empty_matchByte (tag : BitVec 8) (hne : tag ≠ Pure.TAG_EMPTY) :
    _root_.X86.computePmovmskbAux
      (_root_.X86.computePackedInt (.pcmpeq .b8)
        (AsmCore.word128OfBytesLE (List.replicate 16 Pure.TAG_EMPTY) 0)
        (broadcastByte16 tag)) 16 0#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [matchByteMask16_getLsbD (by simp : (List.replicate 16 Pure.TAG_EMPTY).length = 16) tag hi]
  by_cases hi16 : i < 16
  · simp only [hi16, ↓reduceDIte, List.getElem_replicate, beq_eq_false_iff_ne.mpr hne.symm,
      BitVec.getLsbD_zero]
  · simp only [hi16, ↓reduceDIte, BitVec.getLsbD_zero]

private theorem replicate16_empty_matchEmpty_ne_zero :
    _root_.X86.computePmovmskbAux
      (_root_.X86.computePackedInt (.pcmpeq .b8)
        (AsmCore.word128OfBytesLE (List.replicate 16 Pure.TAG_EMPTY) 0)
        (broadcastByte16 Pure.TAG_EMPTY)) 16 0#64 ≠ 0#64 := by
  intro h0
  have hAll := (matchEmptyMask16_eq_zero_iff
    (by simp : (List.replicate 16 Pure.TAG_EMPTY).length = 16)).mp h0
  have h00 := hAll 0 (by omega)
  simp at h00

private theorem bvInsertBits_0_16_trunc16 (base : BitVec 64) (v : BitVec 16) :
    (bvInsertBits 0 16 base (v.zeroExtend 64)).truncate 16 = v := by
  have h65_t : ∀ j < 16, (65535#64 : BitVec 64).getLsbD j = true := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [bvInsertBits, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hi, decide_true, Bool.true_and, Nat.sub_zero]
  have hi64 : i < 64 := by omega
  simp [hi64]
  have h65 : (65535#64 : BitVec 64)[i] = true := h65_t i hi
  simp [h65]

private theorem sum16_base_irrel (base ePrev eAt : BitVec 64) :
    BitVec.truncate 16
      (BitVec.ofNat 32 (bvCtz (BitVec.truncate 32 eAt ||| 65536#32)) +
        (BitVec.truncate 32
            (if (BitVec.truncate 16 ePrev == 0#16) = true then
              bvInsertBits 0 16 base (BitVec.zeroExtend 64 31#16)
            else
              bvInsertBits 0 16 base
                (BitVec.zeroExtend 64 (15#16 - BitVec.ofNat 16 (bvClz (BitVec.truncate 16 ePrev))))) ^^^
          15#32)) =
    BitVec.truncate 16
      (BitVec.ofNat 32 (bvCtz (BitVec.truncate 32 eAt ||| 65536#32)) +
        (BitVec.truncate 32
            (if (BitVec.truncate 16 ePrev == 0#16) = true then
              bvInsertBits 0 16 0#64 31#64
            else
              bvInsertBits 0 16 (bvInsertBits 0 16 0#64 31#64)
                (BitVec.zeroExtend 64 (15#16 - BitVec.ofNat 16 (bvClz (BitVec.truncate 16 ePrev))))) ^^^
          15#32)) := by
  have hTruncAdd : ∀ (a b1 b2 : BitVec 32), b1.truncate 16 = b2.truncate 16 →
      (a + b1).truncate 16 = (a + b2).truncate 16 := by
    intro a b1 b2 hb
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat hb
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add] at h1 ⊢
    have hDvd : 2 ^ 16 ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd _ hDvd, Nat.mod_mod_of_dvd _ hDvd,
        Nat.add_mod, Nat.add_mod a.toNat b2.toNat, h1]
  apply hTruncAdd
  have hXor16 : ∀ (x y : BitVec 64), x.truncate 16 = y.truncate 16 →
      (x.truncate 32 ^^^ 15#32).truncate 16 = (y.truncate 32 ^^^ 15#32).truncate 16 := by
    intro x y hxy
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hxyi := congrArg (fun u : BitVec 16 => u.getLsbD i) hxy
    have hi32 : i < 32 := by omega
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi, hi32,
      decide_true, Bool.true_and] at hxyi ⊢
    rw [hxyi]
  apply hXor16
  split
  · rw [bvInsertBits_0_16_trunc16 base 31#16]
    simpa using (bvInsertBits_0_16_trunc16 0#64 31#16).symm
  · rw [bvInsertBits_0_16_trunc16 base _, bvInsertBits_0_16_trunc16 _ _]

private theorem cmp16_ugt_false_le15 {x : BitVec 16}
    (h : evalCmpPred (L2.cmpPredInvert CmpPred.ule) W.w16 x 15#16 ≠ true) :
    x.toNat ≤ 15 := by
  simp only [L2.cmpPredInvert, evalCmpPred] at h
  by_cases hle : x.toNat ≤ 15
  · exact hle
  · exfalso; apply h
    simp [BitVec.ult, W.bits]; omega

private theorem sepExists3_dep {α β γ : Type} {P : X86.SepProp} {Q : α → β → γ → Prop}
    {R : γ → X86.SepProp} (a : α) (b : β) (c : γ) (hQ : Q a b c) (hR : P ⊢ R c) :
    P ⊢ ∃ₛ x, ∃ₛ y, ∃ₛ z, ⌜Q x y z⌝ ∗ R z :=
  X86.Entails.trans (X86.pure_sepConj_intro_left hQ hR)
    (X86.Entails.trans (X86.sepExists_intro (fun z => ⌜Q a b z⌝ ∗ R z) c)
      (X86.Entails.trans (X86.sepExists_intro (fun y => ∃ₛ z, ⌜Q a y z⌝ ∗ R z) b)
        (X86.sepExists_intro (fun x => ∃ₛ y, ∃ₛ z, ⌜Q x y z⌝ ∗ R z) a)))

public section

set_option maxRecDepth 8000 in
/-- Whole-atom ProofLib V5 proof of `hashbrown_remove`. -/
theorem hbRemove_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (block : BitVec 64 → Nat → X86.SepProp) (mapPtr k : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (hCode : ctx ⊢ CodeAtomLoaded hbRemoveAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.atomAddr hbRemoveAtom.id) ctx
      (hbRemoveFnSpec block mapPtr k entries m tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun _ => pl.atomAddr hbRemoveAtom.id
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun _ => 16, tls := tls }
  let P : MidProg := MidProg.empty.add 0 hashbrown_removeCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env :=
    x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_cert_sysv6Ret2Cc
      (fun _ _ _ _ => hashbrown_removeLowerCert (calleeStack := env.stackOf)
        (X86AtomEnvExtOk.leaf (cert := hashbrown_removeCert) hCode rfl rfl hNoExt))
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_cert_sysv6Ret2Cc fun args => ?_
  dsimp only [hbRemoveV4Spec]; split
  · rename_i p key a2 a3 a4 a5
    refine X86.pure_sepConj_elim_left fun ⟨hp, hkey⟩ => ?_; subst hp; subst hkey
    let Post : List Val → X86.SepProp := fun rets =>
      ∃ₛ tag val : BitVec 64, ∃ₛ entries' : List Pure.BucketEntry,
        ⌜rets = [.int .w64 tag, .int .w64 val] ∧
          entries'.length = entries.length ∧
          entries'.countP Pure.BucketEntry.isDeleted ≤
            entries.countP Pure.BucketEntry.isDeleted + (if (assocLookup key m).isSome then 1 else 0) ∧
          match assocLookup key m with
          | none => tag = 0#64
          | some v => tag = 1#64 ∧ val = v⌝ ∗
        U64MapOwn block p entries' (cliMapErase key m)
    change U64MapOwn block p entries m ⊢
      wpProgCall x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o) 0 ccSysv6Ret2
        [.int .w64 p, .int .w64 key, a2, a3, a4, a5] Post
    conv => lhs; unfold U64MapOwn
    refine X86.sepExists_elim fun h => ?_
    refine X86.pure_sepConj_elim_left fun ⟨hNe, hAl, hBd, hInv, hRef⟩ => ?_
    let A := progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
    let PostB : List Val → X86.SepProp := fun rets => |==> Post rets
    -- Step Block 0 via `wpProgCall_enter` so `|==>` is available at `.ret` for `bucketSlotOwn_to_uninit`
    refine wpProgCall_enter (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    have hNoAllocas : hashbrown_removeCert.toMidFn.fn.allocas = [] := rfl
    simp only [hNoAllocas, midAllocaRes_nil, x86V4Arch.logic.sepConj_emp, x86V4Arch.logic.emp_sepConj]
    change (rawMapHdrOwn p .full h ∗ TableBackingOwn block h entries) ⊢
      wpFnTerm A .erased env.toV4 env.callCfg hashbrown_removeCert.toMidFn.fn ab PostB PostB
        (fun o _ => runCfg.onExit o) _
    conv => lhs; simp only [rawMapHdrOwn, X86.ptsToU64]
    prog_steps_block
    let h2Ext : BitVec 64 := (((Pure.FX_SEED * key) >>> 57).truncate 32).zeroExtend 64
    have h57 : (BitVec.ofNat 64 (0x39#8).toNat).toNat % W.w64.bits = 57 := by simp [W.bits]
    have h32 : (BitVec.ofNat 64 (0x20#8).toNat).toNat % W.w64.bits = 32 := by simp [W.bits]
    suffices hAfterBcast : ∀ (v0 v1 v2 bcastVec emptyVec : BitVec 128),
        v0 = h2Ext.zeroExtend 128 →
        v1 = _root_.X86.computePackedInt (.punpckl .b8) v0 v0 →
        v2 = _root_.X86.computeSseShuffle .pshuflw v1 0#8 →
        bcastVec = _root_.X86.computeSseShuffle .pshufd v2 0x44#8 →
        emptyVec = ~~~0#128 →
        (X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
         X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
         X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
         X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items)) ∗
        TableBackingOwn block h entries ⊢ _ by
      exact hAfterBcast _ _ _ _ _ rfl rfl rfl rfl rfl
    intro v0 v1 v2 bcastVec emptyVec hv0 hv1 hv2 hBcastRaw hEmptyRaw
    have hBcastEq : bcastVec = broadcastByte16 (Pure.h2Tag key) := by
      rw [hBcastRaw, hv2, hv1, hv0]
      have htr : h2Ext.truncate 8 = Pure.h2Tag key := by
        rw [← x86_h2Tag_eq key]
        exact trunc8_zext64_trunc32 ((Pure.FX_SEED * key) >>> 57)
      simpa [htr] using sse2_broadcast_seq_eq h2Ext
    refine wpOps_isaRaw_eval (A := A) (vs := [.int .w64 h2Ext]) (out := .v128 v0)
      rfl (by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero, Option.getD_some,
          Bool.false_eq_true, ↓reduceIte, h57]
        rfl)
      (fun _ hr _ => hr.trans (congrArg (fun x => [Val.v128 x]) hv0.symm)) ?_
    refine wpOps_isaRaw_eval (A := A) (vs := [.v128 v0, .v128 v0]) (out := .v128 v1)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.v128 x]) hv1.symm)) ?_
    prog_steps_block
    refine wpOps_isaRaw_eval (A := A) (vs := [.v128 v1, .int .w8 0#8]) (out := .v128 v2)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.v128 x]) hv2.symm)) ?_
    prog_steps_block
    refine wpOps_isaRaw_eval (A := A) (vs := [.v128 v2, .int .w8 0x44#8]) (out := .v128 bcastVec)
      rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.v128 x]) hBcastRaw.symm)) ?_
    prog_steps_block 1; prog_term
    simp only [Bool.false_eq_true, ↓reduceIte, h32]
    have hHashEq :
        ((0x517cc1b727220a95#64 * key) >>> 32) ^^^ (0x517cc1b727220a95#64 * key) = Pure.fxHash key := by
      simpa [Pure.FX_SEED] using x86_fxHash_eq key
    have hEmptyEq : emptyVec = broadcastByte16 Pure.TAG_EMPTY :=
      hEmptyRaw.trans not_zero_128_eq_broadcast_empty
    rw [hHashEq, ← hEmptyRaw]
    clear hEmptyRaw hBcastRaw hv2 hv1 hv0 v2 v1 v0 h2Ext hHashEq h32 h57
    -- Now split on `entries = []` (unallocated) vs `entries ≠ []` (allocated)
    by_cases hEmptyEntries : entries = []
    · -- Unallocated path: `bucketMask = 0`, `ctrl` points to persistent 16x `TAG_EMPTY`
      have hIsEmptyT : entries.isEmpty = true := by simp [hEmptyEntries]
      have hmNil : m = [] := by
        obtain ⟨_, hLenM, _⟩ := hRef
        rw [hEmptyEntries] at hLenM; simp at hLenM
        cases m with | nil => rfl | cons _ _ => simp at hLenM
      conv => lhs; simp only [TableBackingOwn, hIsEmptyT, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ⌜entries = [] ∧ h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64 ∧
          h.ctrl ≠ 0#64 ∧ h.ctrl.toNat % 16 = 0 ∧ h.ctrl.toNat + 16 ≤ 2 ^ 64⌝ ∗
        (X86.ptsTo h.ctrl .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
         (X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
          X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
          X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
          X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items)))) ?_
      refine X86.pure_sepConj_elim_left fun ⟨_, hMask0, hGr0, hIt0, hCtrlNe, hCtrlAl, hCtrlBd⟩ => ?_
      -- Step Block 1: load persistent 16x `TAG_EMPTY`, `pcmpeqb` with `bcastVec` -> `0#64`
      prog_steps_block
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte]
      refine wpOps_load_slice_erased (A := A) (w := .w128)
        (base := h.ctrl) (dq := .discarded) (bs := List.replicate 16 Pure.TAG_EMPTY) (off := 0)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
            hMask0, BitVec.and_zero, BitVec.add_zero])
        (by simp [MemW.bytes]) ?_
      suffices hEmptyProbe : ∀ (grp128 cmpM cmpE : BitVec 128) (mMask eMask : BitVec 64),
          grp128 = AsmCore.word128OfBytesLE (List.replicate 16 Pure.TAG_EMPTY) 0 →
          cmpM = _root_.X86.computePackedInt (.pcmpeq .b8) grp128 bcastVec →
          mMask = _root_.X86.computePmovmskbAux cmpM 16 0#64 →
          cmpE = _root_.X86.computePackedInt (.pcmpeq .b8) grp128 emptyVec →
          eMask = _root_.X86.computePmovmskbAux cmpE 16 0#64 →
          X86.ptsTo h.ctrl .discarded (List.replicate 16 Pure.TAG_EMPTY) ∗
          (X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
           X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
           X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
           X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items)) ⊢ _ by
        exact hEmptyProbe _ _ _ _ _ rfl rfl rfl rfl rfl
      intro grp128 cmpM cmpE mMask eMask hG hCM hMM hCE hEM
      have hDec : Val.decodeLE .w128 (((List.replicate 16 Pure.TAG_EMPTY).drop 0).take MemW.w128.bytes) =
          .v128 grp128 := by simp [Val.decodeLE, MemW.bytes, hG]
      rw [hDec]
      refine wpOps_isaRaw_eval (A := A) (vs := [.v128 grp128, .v128 bcastVec]) (out := .v128 cmpM)
        rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.v128 x]) hCM.symm)) ?_
      refine wpOps_isaRaw_eval (A := A) (vs := [.v128 cmpM]) (out := .int .w64 mMask)
        rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hMM.symm)) ?_
      prog_steps_block
      have hM0 : mMask = 0#64 := by
        rw [hMM, hCM, hG, hBcastEq]
        exact replicate16_empty_matchByte (Pure.h2Tag key) (h2Tag_ne_empty key)
      rw [hM0]
      simp only [show BitVec.truncate W.w32.bits 0#64 = 0#32 from rfl, BitVec.and_self,
        beq_self_eq_true, ↓reduceIte]
      -- Step Block 5: `pcmpeqb` with `emptyVec` -> `≠ 0#64` -> Block 10 returns `(0#64, _)`
      prog_steps_block
      refine wpOps_isaRaw_eval (A := A) (vs := [.v128 grp128, .v128 emptyVec]) (out := .v128 cmpE)
        rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.v128 x]) hCE.symm)) ?_
      refine wpOps_isaRaw_eval (A := A) (vs := [.v128 cmpE]) (out := .int .w64 eMask)
        rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hEM.symm)) ?_
      prog_steps_block
      have hEMaskLt : eMask.toNat < 2 ^ 16 := by rw [hEM]; exact pmovmskb_lt_65536 _
      have hENe : eMask ≠ 0#64 := by
        rw [hEM, hCE, hG, hEmptyEq]; exact replicate16_empty_matchEmpty_ne_zero
      split
      · rename_i _
        prog_steps_block
        simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        dsimp only [PostB, Post]
        refine X86.Entails.trans ?_ (X86.bupd_intro _)
        refine sepExists3_dep 0#64 (Pure.fxHash key &&& h.bucketMask) entries
          ⟨rfl, rfl, by omega, by simp [hmNil, assocLookup]⟩ ?_
        rw [show cliMapErase key m = m by simp [hmNil, cliMapErase]]
        unfold U64MapOwn rawMapHdrOwn X86.ptsToU64
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ h)
        refine X86.pure_sepConj_intro_left ⟨hNe, hAl, hBd, hInv, hRef⟩ ?_
        simp only [TableBackingOwn, hIsEmptyT, ↓reduceIte]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          (X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
           X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
           X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
           X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items)) ∗
          X86.ptsTo h.ctrl .discarded (List.replicate 16 Pure.TAG_EMPTY)) ?_
        refine X86.sepConj_mono_right _ ?_
        exact X86.pure_sepConj_intro_left ⟨hEmptyEntries, hMask0, hGr0, hIt0, hCtrlNe, hCtrlAl, hCtrlBd⟩
          X86.Entails.rfl
      · rename_i hCondF
        simp only [L2.cmpPredInvert, evalCmpPred] at hCondF
        exact False.elim (hCondF ((mask16_trunc32_ne_zero_iff hEMaskLt).mpr hENe))
    · -- Allocated path: `entries ≠ []`, `buckets = 2^k ≥ 4`
      have hIsEmptyF : entries.isEmpty = false := by
        cases entries with | nil => exact False.elim (hEmptyEntries rfl) | cons _ _ => rfl
      have hInvOrig := hInv
      rcases hInv with ⟨hNil, _, _⟩ | ⟨kPow, hk2, hk30, hLenK, _, _, _, _⟩
      · exact False.elim (hEmptyEntries hNil)
      have hbEntries : entries.length = 4 ∨ entries.length = 8 ∨ 16 ≤ entries.length := by
        rw [hLenK]; exact pow2_ge_four_cases hk2
      have hPosB : 0 < entries.length := by rw [hLenK]; exact Nat.pow_pos (by omega)
      have hLe30 : 2 ^ kPow ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
      have hPow30 : 2 ^ 30 = 1073741824 := by decide
      let buckets := entries.length
      let allocBase := h.ctrl - BitVec.ofNat 64 (16 * buckets)
      let req := tableAllocBytes16 buckets
      let mbs := mirrorCtrlBytes16 buckets (entries.map Pure.BucketEntry.ctrlByte)
      have hmbsLen : mbs.length = buckets + 16 :=
        mirrorCtrlBytes16_length (List.length_map _) hbEntries
      conv => lhs; simp only [TableBackingOwn, hIsEmptyF, Bool.false_eq_true, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ⌜h.bucketMask = BitVec.ofNat 64 (buckets - 1) ∧
          allocBase ≠ 0#64 ∧ allocBase.toNat % 16 = 0 ∧
          h.ctrl.toNat = allocBase.toNat + 16 * buckets ∧
          allocBase.toNat + req ≤ X86.X86_USER_VA_LIMIT.toNat ∧
          allocBase.toNat + req ≤ 2 ^ 64⌝ ∗
        ((X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
          X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
          block allocBase req) ∗
         X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
         X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗
         TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs)) ?_
      refine X86.pure_sepConj_elim_left fun ⟨hMask, hBaseNe, hBaseAl, hCtrlNat, hVa, hBd64⟩ => ?_
      -- Abstract read-only header+block slice as `RoHdr` so `sep_perm` stays tiny!
      suffices hWithRo : ∀ (RoHdr : X86.SepProp),
          (∀ (gr' it' : BitVec 64) (entries' : List Pure.BucketEntry),
            entries'.length = buckets →
            SwissTableInv16 entries' gr'.toNat it'.toNat →
            Pure.RefinesAssocMap entries' (cliMapErase key m) →
            RoHdr ∗
            X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 gr') ∗
            X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 it') ∗
            TableBucketsOwn h.ctrl entries' ∗
            X86.ptsTo h.ctrl .full (mirrorCtrlBytes16 buckets (entries'.map Pure.BucketEntry.ctrlByte)) ⊢
              U64MapOwn block p entries' (cliMapErase key m)) →
          RoHdr ∗
          X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
          X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗
          TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
            wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_removeCert.toMidFn.fn ab
              PostB PostB (fun o _ => runCfg.onExit o) 1
              [.int .w64 0#64, .int .w64 h.ctrl, .int .w64 (Pure.fxHash key),
               .int .w64 key, .int .w64 p, .int .w64 h.bucketMask, .int .w64 0#64,
               .v128 bcastVec, .v128 emptyVec] by
        let ro :=
          X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
          X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
          block allocBase req
        refine hWithRo ro fun gr' it' entries' hLen' hInv' hRef' => ?_
        have hIsEmptyF' : entries'.isEmpty = false := by
          cases entries' with | nil => simp [buckets] at hLen'; omega | cons _ _ => rfl
        let h' : RawMapHdr := { ctrl := h.ctrl, bucketMask := h.bucketMask, growthLeft := gr', items := it' }
        unfold U64MapOwn
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ h')
        refine X86.pure_sepConj_intro_left ⟨hNe, hAl, hBd, hInv', hRef'⟩ ?_
        simp only [rawMapHdrOwn, X86.ptsToU64, TableBackingOwn, hIsEmptyF', Bool.false_eq_true, ↓reduceIte,
          h', hLen']
        dsimp only [ro]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          ((X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
            X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
            X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 gr') ∗
            X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 it')) ∗
           (block allocBase req ∗ TableBucketsOwn h.ctrl entries' ∗
            X86.ptsTo h.ctrl .full (mirrorCtrlBytes16 buckets (entries'.map Pure.BucketEntry.ctrlByte))))) ?_
        refine X86.sepConj_mono_right _ ?_
        exact X86.pure_sepConj_intro_left ⟨hMask, hBaseNe, hBaseAl, hCtrlNat, hVa, hBd64⟩ X86.Entails.rfl
      intro RoHdr hPackAny
      let FullHdr := RoHdr ∗
        X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
        X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items)
      -- Erase handler (Blocks 7, 8, 9, 10) for any hit slot `idx` with `entries[idx] = .full key v'`
      have hEraseHit : ∀ (idx : Nat) (hIdxLt : idx < buckets) (v' : BitVec 64),
          entries[idx] = .full key v' →
          RoHdr ∗
          X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
          X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗
          TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
            wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_removeCert.toMidFn.fn ab
              PostB PostB (fun o _ => runCfg.onExit o) 7
              [.int .w64 h.ctrl, .int .w64 p, .int .w64 h.bucketMask,
               .int .w64 (BitVec.ofNat 64 idx),
               .int .w64 (h.ctrl - (BitVec.ofNat 64 idx <<< 4))] := by
        intro idx hIdxLt v' hSlotFull
        have hHitLk : assocLookup key m = some v' :=
          lookup16_hit_sound hRef (by rw [List.getElem?_eq_getElem hIdxLt, hSlotFull])
        let prevPos := groupBeforeOffset16 buckets idx
        have hPrevLt : prevPos < buckets := by
          unfold prevPos groupBeforeOffset16; exact Nat.mod_lt _ hPosB
        have hPrevEq : ((BitVec.ofNat 64 idx + 0xfffffffffffffff0#64) &&& h.bucketMask) =
            BitVec.ofNat 64 prevPos := by
          rw [hMask, show buckets = 2 ^ kPow from hLenK]
          simpa [prevPos, buckets, hLenK] using prevGroupPos16_eq hk2 hk30 (by rw [← hLenK]; exact hIdxLt)
        let grpPrevBs := (mbs.drop prevPos).take 16
        let grpAtBs := (mbs.drop idx).take 16
        have hPrevLen : grpPrevBs.length = 16 := by
          simp only [grpPrevBs, List.length_take, List.length_drop, hmbsLen]
          exact Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.add_le_add_right (Nat.le_of_lt hPrevLt) 16))
        have hAtLen : grpAtBs.length = 16 := by
          simp only [grpAtBs, List.length_take, List.length_drop, hmbsLen]
          exact Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.add_le_add_right (Nat.le_of_lt hIdxLt) 16))
        have hPrevByte : ∀ (l : Nat) (hl : l < 16), grpPrevBs[l]'(by omega) = groupLaneByte16 entries prevPos l :=
          fun l hl => mirrorCtrlBytes16_slice16_getElem hbEntries hPrevLt hl
        have hAtByte : ∀ (l : Nat) (hl : l < 16), grpAtBs[l]'(by omega) = groupLaneByte16 entries idx l :=
          fun l hl => mirrorCtrlBytes16_slice16_getElem hbEntries hIdxLt hl
        -- Shared Block 9 handler parameterized by `(repl : BucketEntry, gr' : BitVec 64, tagVal : BitVec 64)`
        have hBlk9 : ∀ (repl : Pure.BucketEntry) (gr' tagVal : BitVec 64),
            (repl = .empty ∨ repl = .deleted) →
            tagVal.truncate 8 = repl.ctrlByte →
            1 ≤ h.items.toNat →
            SwissTableInv16 (entries.set idx repl) gr'.toNat (h.items.toNat - 1) →
            RoHdr ∗
            X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 gr') ∗
            X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗
            TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_removeCert.toMidFn.fn ab
                PostB PostB (fun o _ => runCfg.onExit o) 9
                [.int .w64 (BitVec.ofNat 64 prevPos), .int .w64 h.ctrl, .int .w64 tagVal,
                 .int .w64 p, .int .w64 (BitVec.ofNat 64 idx),
                 .int .w64 (h.ctrl - (BitVec.ofNat 64 idx <<< 4))] := by
          intro repl gr' tagVal hRepl hTagTr hItemsPos hInvNew
          prog_steps_block
          simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte]
          -- Store 1: primary ctrl byte at `h.ctrl + idx`
          refine X86.Entails.trans (by sep_perm : _ ⊢
            X86.ptsTo h.ctrl .full mbs ∗
            (RoHdr ∗ X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 gr') ∗
             X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗ TableBucketsOwn h.ctrl entries)) ?_
          refine wpOps_store_slice_u8_erased (A := A)
            (base := h.ctrl) (bs := mbs) (off := idx) (b := repl.ctrlByte)
            (by simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.getD_some, Val.as64])
            (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, W.bits,
                  hTagTr, Val.encodeLE, Val.asInt, ↓reduceDIte])
            (by rw [hmbsLen]; omega) ?_
          change (X86.ptsTo h.ctrl .full (mbs.set idx repl.ctrlByte) ∗ _) ⊢ _
          prog_steps_block
          -- Store 2: mirror ctrl byte at `h.ctrl + (prevPos + 16)` = `h.ctrl + mirrorWriteOffset16 buckets idx`
          let mOff := mirrorWriteOffset16 buckets idx
          have hmOffLt : mOff < (mbs.set idx repl.ctrlByte).length := by
            simp only [List.length_set, hmbsLen, mOff, mirrorWriteOffset16]
            have : (idx + buckets - 16 % buckets) % buckets < buckets := Nat.mod_lt _ hPosB
            omega
          refine wpOps_store_slice_u8_erased (A := A)
            (base := h.ctrl) (bs := mbs.set idx repl.ctrlByte) (off := mOff) (b := repl.ctrlByte)
            (by
              simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some, Val.as64]
              have hOf : BitVec.ofNat 64 mOff = BitVec.ofNat 64 prevPos + 16#64 := by
                dsimp only [mOff, mirrorWriteOffset16, prevPos, groupBeforeOffset16]
                rw [BitVec.ofNat_add]
              rw [hOf, BitVec.add_assoc])
            (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, W.bits,
                  hTagTr, Val.encodeLE, Val.asInt, ↓reduceDIte])
            hmOffLt ?_
          change (X86.ptsTo h.ctrl .full ((mbs.set idx repl.ctrlByte).set mOff repl.ctrlByte) ∗ _) ⊢ _
          have hmbsNew : (mbs.set idx repl.ctrlByte).set mOff repl.ctrlByte =
              mirrorCtrlBytes16 buckets ((entries.set idx repl).map Pure.BucketEntry.ctrlByte) :=
            mirrorCtrlBytes16_set_ctrl hbEntries hIdxLt
          rw [hmbsNew]
          prog_steps_block
          -- RMW: decrement `items` at `p + 24`
          refine X86.Entails.trans (by sep_perm : _ ⊢
            X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗
            (RoHdr ∗ X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 gr') ∗
             TableBucketsOwn h.ctrl entries ∗
             X86.ptsTo h.ctrl .full (mirrorCtrlBytes16 buckets ((entries.set idx repl).map Pure.BucketEntry.ctrlByte)))) ?_
          refine wpOps_rmwAtm_u64_erased (A := A) (rop := .sub) (ord := .seqCst)
            (a := p + 24#64) (oldVal := h.items) (argVal := 1#64) (newVal := h.items - 1#64)
            (by simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.getD_some, Val.as64])
            (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some])
            (evalRmwVal_sub_w64 _ _) ?_
          change (X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 (h.items - 1#64)) ∗ _) ⊢ _
          refine wpOps_pure_step (A := A) (wpOps_pure_step (A := A) ?_)
          simp only [evalCorePureOp, evalBinOp, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte]
          -- Focus bucket slot `idx`, load `v'`, then bupd slot to uninit (`BucketSlotOwn _ repl`)!
          have hValAddr : (h.ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff8#64 =
              bucketSlotAddr h.ctrl idx + 8#64 :=
            bucketSlotAddr_x86_val h.ctrl (by omega)
          have hSlotFocus := tableBucketsOwn_focus h.ctrl entries hIdxLt
          rw [hSlotFull] at hSlotFocus
          dsimp only [BucketSlotOwn] at hSlotFocus
          refine X86.Entails.trans (by sep_perm : _ ⊢
            TableBucketsOwn h.ctrl entries ∗
            (RoHdr ∗ X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 gr') ∗
             X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 (h.items - 1#64)) ∗
             X86.ptsTo h.ctrl .full (mirrorCtrlBytes16 buckets ((entries.set idx repl).map Pure.BucketEntry.ctrlByte)))) ?_
          refine X86.Entails.trans (X86.sepConj_mono_left _ hSlotFocus) ?_
          conv => lhs; rw [X86.sepConj_assoc]
          refine wpOps_load_slice_erased (A := A) (w := .w64)
            (base := bucketSlotAddr h.ctrl idx) (dq := .full)
            (bs := AsmCore.leBytes64 key ++ AsmCore.leBytes64 v') (off := 8)
            (by
              simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
              exact hValAddr)
            (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
          rw [val_decodeLE_w64_leBytes64_snd]
          change (X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 key ++ AsmCore.leBytes64 v') ∗ _) ⊢ _
          prog_steps_block; prog_steps_block
          -- Convert bucket slot `(key, v')` to uninit (`BucketSlotOwn (bucketSlotAddr h.ctrl idx) repl`) via `bupd`!
          have hToUninit :
              X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 key ++ AsmCore.leBytes64 v') ⊢
                |==> BucketSlotOwn (bucketSlotAddr h.ctrl idx) repl := by
            have hU := bucketSlotOwn_to_uninit (bucketSlotAddr h.ctrl idx) (.full key v')
            dsimp only [BucketSlotOwn] at hU
            rcases hRepl with rfl | rfl <;> exact hU
          dsimp only [PostB, Post]
          refine X86.Entails.trans (X86.sepConj_mono_left _ hToUninit) ?_
          refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
          have hDelLe : (entries.set idx repl).countP Pure.BucketEntry.isDeleted ≤
              entries.countP Pure.BucketEntry.isDeleted + (if (assocLookup key m).isSome then 1 else 0) := by
            have hIsS : (assocLookup key m).isSome = true := by simp [hHitLk]
            simp only [hIsS, ↓reduceIte]
            have hCnt : (entries.set idx repl).countP Pure.BucketEntry.isDeleted +
                (if Pure.BucketEntry.isDeleted entries[idx] then 1 else 0) =
                entries.countP Pure.BucketEntry.isDeleted + (if Pure.BucketEntry.isDeleted repl then 1 else 0) := by
              have aux : ∀ (xs : List Pure.BucketEntry) (i : Nat) (hi : i < xs.length) (x : Pure.BucketEntry),
                  (xs.set i x).countP Pure.BucketEntry.isDeleted + (if Pure.BucketEntry.isDeleted xs[i] then 1 else 0) =
                  xs.countP Pure.BucketEntry.isDeleted + (if Pure.BucketEntry.isDeleted x then 1 else 0) := by
                intro xs
                induction xs with
                | nil => intro _ hi; simp at hi
                | cons a rest ih =>
                  intro i hi x
                  cases i with
                  | zero => simp [List.countP_cons]; omega
                  | succ i' =>
                    have h := ih i' (by simp at hi; omega) x
                    simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ]
                    omega
              exact aux entries idx hIdxLt repl
            rcases hRepl with rfl | rfl <;> simp [hSlotFull, Pure.BucketEntry.isDeleted] at hCnt <;> omega
          refine sepExists3_dep 1#64 v' (entries.set idx repl)
            ⟨rfl, List.length_set, hDelLe, by simp [hHitLk]⟩ ?_
          have hPackSlot :
              BucketSlotOwn (bucketSlotAddr h.ctrl idx) repl ∗
              ((∀ₛ e' : Pure.BucketEntry, BucketSlotOwn (bucketSlotAddr h.ctrl idx) e' -∗
                TableBucketsOwn h.ctrl (entries.set idx e')) ∗
               (RoHdr ∗ X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 gr') ∗
                X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 (h.items - 1#64)) ∗
                X86.ptsTo h.ctrl .full (mirrorCtrlBytes16 buckets ((entries.set idx repl).map Pure.BucketEntry.ctrlByte)))) ⊢
              RoHdr ∗ X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 gr') ∗
              X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 (h.items - 1#64)) ∗
              TableBucketsOwn h.ctrl (entries.set idx repl) ∗
              X86.ptsTo h.ctrl .full (mirrorCtrlBytes16 buckets ((entries.set idx repl).map Pure.BucketEntry.ctrlByte)) := by
            refine X86.Entails.trans (by sep_perm : _ ⊢
              ((∀ₛ e' : Pure.BucketEntry, BucketSlotOwn (bucketSlotAddr h.ctrl idx) e' -∗
                TableBucketsOwn h.ctrl (entries.set idx e')) ∗
               BucketSlotOwn (bucketSlotAddr h.ctrl idx) repl) ∗
              (RoHdr ∗ X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 gr') ∗
               X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 (h.items - 1#64)) ∗
               X86.ptsTo h.ctrl .full (mirrorCtrlBytes16 buckets ((entries.set idx repl).map Pure.BucketEntry.ctrlByte)))) ?_
            refine X86.Entails.trans (X86.sepConj_mono_left _
              (X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepForall_elim _ repl))
                (X86.sepImp_elim X86.Entails.rfl))) ?_
            sep_perm
          refine X86.Entails.trans hPackSlot ?_
          exact hPackAny gr' (h.items - 1#64) (entries.set idx repl) List.length_set
            (by rw [u64_sub_one_toNat hItemsPos]; exact hInvNew)
            (refinesAssocMap_erase hInvOrig hRef hIdxLt hSlotFull hRepl)
        -- Step Block 7: load `grpPrevBs` and `grpAtBs`, compute `eMaskBefore` & `eMaskAt`, `bsr16` + `ctz32`
        prog_steps_block
        refine X86.Entails.trans (by sep_perm : _ ⊢
          X86.ptsTo h.ctrl .full mbs ∗
          (RoHdr ∗ X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
           X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗ TableBucketsOwn h.ctrl entries)) ?_
        refine wpOps_load_slice_erased (A := A) (w := .w128)
          (base := h.ctrl) (dq := .full) (bs := mbs) (off := prevPos)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
              hPrevEq])
          (by rw [hmbsLen]; simp [MemW.bytes]; omega) ?_
        change (X86.ptsTo h.ctrl .full mbs ∗ _) ⊢ _
        suffices hBlk7Gen : ∀ (gPrev gAt cmpPrev cmpAt : BitVec 128) (ePrev eAt : BitVec 64),
            gPrev = AsmCore.word128OfBytesLE grpPrevBs 0 →
            gAt = AsmCore.word128OfBytesLE grpAtBs 0 →
            cmpPrev = _root_.X86.computePackedInt (.pcmpeq .b8) gPrev emptyVec →
            ePrev = _root_.X86.computePmovmskbAux cmpPrev 16 0#64 →
            cmpAt = _root_.X86.computePackedInt (.pcmpeq .b8) gAt emptyVec →
            eAt = _root_.X86.computePmovmskbAux cmpAt 16 0#64 →
            X86.ptsTo h.ctrl .full mbs ∗
            (RoHdr ∗ X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
             X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗ TableBucketsOwn h.ctrl entries) ⊢ _ by
          exact hBlk7Gen _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
        intro gPrev gAt cmpPrev cmpAt ePrev eAt hGP hGA hCP hEP hCA hEA
        have hDecPrev : Val.decodeLE .w128 ((mbs.drop prevPos).take MemW.w128.bytes) = .v128 gPrev := by
          simp only [Val.decodeLE, MemW.bytes, hGP, grpPrevBs]
        rw [hDecPrev]
        prog_steps_block
        rw [← (show emptyVec = ~~~0#128 from hEmptyEq.trans not_zero_128_eq_broadcast_empty.symm)]
        refine wpOps_isaRaw_eval (A := A) (vs := [.v128 gPrev, .v128 emptyVec]) (out := .v128 cmpPrev)
          rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.v128 x]) hCP.symm)) ?_
        refine wpOps_isaRaw_eval (A := A) (vs := [.v128 cmpPrev]) (out := .int .w64 ePrev)
          rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hEP.symm)) ?_
        prog_steps_block
        have hDecAt : Val.decodeLE .w128 ((mbs.drop idx).take 16) = .v128 gAt := by
          simp only [Val.decodeLE, hGA, grpAtBs]
        rw [hDecAt]
        refine wpOps_isaRaw_eval (A := A) (vs := [.v128 gAt, .v128 emptyVec]) (out := .v128 cmpAt)
          rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.v128 x]) hCA.symm)) ?_
        refine wpOps_isaRaw_eval (A := A) (vs := [.v128 cmpAt]) (out := .int .w64 eAt)
          rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hEA.symm)) ?_
        refine X86.Entails.trans (by sep_perm : _ ⊢
          RoHdr ∗ X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
          X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗
          TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs) ?_
        prog_steps_block
        have hEPrev16 : ePrev.toNat < 2 ^ 16 := by rw [hEP]; exact pmovmskb_lt_65536 _
        have hEAt16 : eAt.toNat < 2 ^ 16 := by rw [hEA]; exact pmovmskb_lt_65536 _
        generalize hSumDef :
          BitVec.truncate W.w16.bits
            (BitVec.ofNat W.w32.bits (bvCtz (BitVec.truncate W.w32.bits eAt ||| 65536#32)) +
              (BitVec.truncate W.w32.bits
                  (if (BitVec.truncate W.w16.bits ePrev == 0#16) = true then
                    bvInsertBits 0 16 h.bucketMask (BitVec.zeroExtend 64 31#16)
                  else
                    bvInsertBits 0 16 h.bucketMask
                      (BitVec.zeroExtend W.w64.bits
                        (15#16 - BitVec.ofNat W.w16.bits (bvClz (BitVec.truncate W.w16.bits ePrev))))) ^^^
                15#32)) = sum16
        split
        · -- Branch to Block 9 (`sum16 > 15` -> write `TAG_DELETED`, `growthLeft` unchanged)
          rename_i _
          obtain ⟨hItemsPos, hInvDel⟩ := SwissTableInv16_erase_deleted hInvOrig hIdxLt hSlotFull
          rw [hPrevEq]
          exact hBlk9 .deleted h.growthLeft _ (Or.inr rfl)
            (by rw [bvInsertBits_0_8_trunc]; rfl) hItemsPos hInvDel
        · -- Branch to Block 8 (`sum16 ≤ 15` -> increment `growthLeft`, write `TAG_EMPTY`)
          rename_i hCondF
          have hSumLe16 : sum16.toNat ≤ 15 := cmp16_ugt_false_le15 hCondF
          have hSumLe :
              let d0 := bvInsertBits 0 16 0#64 0x1f#64
              let bsrRes :=
                if ePrev.truncate 16 == 0#16 then d0
                else bvInsertBits 0 16 d0 ((15#16 - BitVec.ofNat 16 (bvClz (ePrev.truncate 16))).zeroExtend 64)
              let lz32 : BitVec 32 := bsrRes.truncate 32 ^^^ 0xf#32
              let tz32 : BitVec 32 := BitVec.ofNat 32 (bvCtz (eAt.truncate 32 ||| 0x10000#32))
              ((tz32 + lz32).truncate 16).toNat ≤ 15 := by
            have hEq := sum16_base_irrel h.bucketMask ePrev eAt
            rw [← hSumDef] at hSumLe16
            dsimp only [W.bits] at hSumLe16
            rw [hEq] at hSumLe16
            exact hSumLe16
          obtain ⟨lz, tz, hlz16, htz16, hSum16, hPrevBit, hAtBit⟩ :=
            remove_empty_window_spec hEPrev16 hEAt16 (by decide : (0#64 : BitVec 64).toNat < 2 ^ 16) hSumLe
          have hPrevEmp : groupLaneByte16 entries prevPos (15 - lz) = Pure.TAG_EMPTY := by
            rw [hEP, hCP, hGP, hEmptyEq,
                matchByteMask16_getLsbD hPrevLen Pure.TAG_EMPTY (by omega)] at hPrevBit
            simp only [show 15 - lz < 16 by omega, ↓reduceDIte, hPrevByte (15 - lz) (by omega)] at hPrevBit
            exact beq_iff_eq.mp hPrevBit
          have hAtEmp : groupLaneByte16 entries idx tz = Pure.TAG_EMPTY := by
            rw [hEA, hCA, hGA, hEmptyEq,
                matchByteMask16_getLsbD hAtLen Pure.TAG_EMPTY (by omega)] at hAtBit
            simp only [htz16, ↓reduceDIte, hAtByte tz htz16] at hAtBit
            exact beq_iff_eq.mp hAtBit
          obtain ⟨hItemsPos, hGrowLt, hInvEmp⟩ :=
            SwissTableInv16_erase_empty hInvOrig hIdxLt hSlotFull hlz16 htz16 hSum16 hPrevEmp hAtEmp
          -- Step Block 8: increment `growthLeft` at `p + 16`, set tag `0xff`, jump to Block 9
          prog_steps_block
          refine X86.Entails.trans (by sep_perm : _ ⊢
            X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
            (RoHdr ∗ X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗
             TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs)) ?_
          refine wpOps_rmwAtm_u64_erased (A := A) (rop := .add) (ord := .seqCst)
            (a := p + 16#64) (oldVal := h.growthLeft) (argVal := 1#64) (newVal := h.growthLeft + 1#64)
            (by simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.getD_some, Val.as64])
            (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some])
            (evalRmwVal_add_w64 _ _) ?_
          change (X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 (h.growthLeft + 1#64)) ∗ _) ⊢ _
          refine X86.Entails.trans (by sep_perm : _ ⊢
            RoHdr ∗ X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 (h.growthLeft + 1#64)) ∗
            X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗
            TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs) ?_
          prog_steps_block 1; prog_term
          rw [hPrevEq]
          exact hBlk9 .empty (h.growthLeft + 1#64) _ (Or.inl rfl)
            (by rw [bvInsertBits_0_8_trunc]; rfl) hItemsPos
            (by rw [u64_add_one_toNat hGrowLt]; exact hInvEmp)
      -- Now run the standard outer/inner probe loop (Blocks 1..6)!
      obtain ⟨sEmpty, hsEmptyLt, lEmpty, hlEmpty16, hEmptyAtS⟩ :=
        SwissTableInv16_first_empty_group hInvOrig hEmptyEntries (Pure.fxHash key)
      have hOneGroup : ∀ (step : Nat) (rdxVal : BitVec 64),
          step ≤ sEmpty →
          (rdxVal &&& h.bucketMask) = BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash key) buckets step) →
          (∀ s < step, ∀ l < 16,
            ¬ isPadLane16 buckets (probeGroupPos16 (Pure.fxHash key) buckets s) l →
            ∀ v, entries[(probeGroupPos16 (Pure.fxHash key) buckets s + l) % buckets]? ≠ some (.full key v)) →
          (∀ (hNextLt : step < sEmpty)
            (hNoUpTo : ∀ s < step + 1, ∀ l < 16,
              ¬ isPadLane16 buckets (probeGroupPos16 (Pure.fxHash key) buckets s) l →
              ∀ v, entries[(probeGroupPos16 (Pure.fxHash key) buckets s + l) % buckets]? ≠ some (.full key v)),
            FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_removeCert.toMidFn.fn ab
                PostB PostB (fun o _ => runCfg.onExit o) 1
                [.int .w64 0#64, .int .w64 h.ctrl,
                 .int .w64 ((BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash key) buckets step) +
                    BitVec.ofNat 64 (16 * step)) + 16#64),
                 .int .w64 key, .int .w64 p, .int .w64 h.bucketMask,
                 .int .w64 (BitVec.ofNat 64 (16 * (step + 1))),
                 .v128 bcastVec, .v128 emptyVec]) →
          FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
            wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_removeCert.toMidFn.fn ab
              PostB PostB (fun o _ => runCfg.onExit o) 1
              [.int .w64 0#64, .int .w64 h.ctrl, .int .w64 rdxVal, .int .w64 key,
               .int .w64 p, .int .w64 h.bucketMask, .int .w64 (BitVec.ofNat 64 (16 * step)),
               .v128 bcastVec, .v128 emptyVec] := by
        intro step rdxVal hStepLe hPosEq hNoPrev hContNext
        let pos := probeGroupPos16 (Pure.fxHash key) buckets step
        have hPosLt : pos < buckets := probeGroupPos16_lt (Pure.fxHash key) hPosB step
        let grpBs := (mbs.drop pos).take 16
        have hGrpLen : grpBs.length = 16 := by
          simp only [grpBs, List.length_take, List.length_drop, hmbsLen]
          exact Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.add_le_add_right (Nat.le_of_lt hPosLt) 16))
        have hGrpByte : ∀ (l : Nat) (hl : l < 16),
            grpBs[l]'(by omega) = groupLaneByte16 entries pos l := fun l hl =>
          mirrorCtrlBytes16_slice16_getElem hbEntries hPosLt hl
        suffices hGen : ∀ (grp128 : BitVec 128), grp128 = AsmCore.word128OfBytesLE grpBs 0 →
            FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_removeCert.toMidFn.fn ab
                PostB PostB (fun o _ => runCfg.onExit o) 1
                [.int .w64 0#64, .int .w64 h.ctrl, .int .w64 rdxVal, .int .w64 key,
                 .int .w64 p, .int .w64 h.bucketMask, .int .w64 (BitVec.ofNat 64 (16 * step)),
                 .v128 bcastVec, .v128 emptyVec] by
          exact hGen _ rfl
        intro grp128 hGrp128
        -- Block 5 (empty check)
        have hBlk5 :
            (∀ l < 16, ¬ isPadLane16 buckets pos l →
              ∀ v, entries[(pos + l) % buckets]? ≠ some (.full key v)) →
            FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_removeCert.toMidFn.fn ab
                PostB PostB (fun o _ => runCfg.onExit o) 5
                [.int .w64 0#64, .int .w64 h.ctrl, .int .w64 (BitVec.ofNat 64 pos), .int .w64 key,
                 .int .w64 p, .int .w64 h.bucketMask, .int .w64 (BitVec.ofNat 64 (16 * step)),
                 .v128 bcastVec, .v128 emptyVec, .v128 grp128] := by
          intro hNoCur
          prog_steps_block
          suffices hGenE : ∀ (cmpEmpty : BitVec 128) (eMask : BitVec 64),
              cmpEmpty = _root_.X86.computePackedInt (.pcmpeq .b8) grp128 emptyVec →
              eMask = _root_.X86.computePmovmskbAux cmpEmpty 16 0#64 →
              FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢ _ by
            exact hGenE _ _ rfl rfl
          intro cmpEmpty eMask hCmpE hEMask
          refine wpOps_isaRaw_eval (A := A) (vs := [.v128 grp128, .v128 emptyVec]) (out := .v128 cmpEmpty)
            rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.v128 x]) hCmpE.symm)) ?_
          refine wpOps_isaRaw_eval (A := A) (vs := [.v128 cmpEmpty]) (out := .int .w64 eMask)
            rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hEMask.symm)) ?_
          prog_steps_block
          have hEMaskLt : eMask.toNat < 2 ^ 16 := by rw [hEMask]; exact pmovmskb_lt_65536 _
          split
          · rename_i hCondT
            simp only [L2.cmpPredInvert, evalCmpPred] at hCondT
            have hENe : eMask ≠ 0#64 := (mask16_trunc32_ne_zero_iff hEMaskLt).mp hCondT
            prog_steps_block
            have hHasEmp : ∃ l < 16, groupLaneByte16 entries pos l = Pure.TAG_EMPTY :=
              Classical.byContradiction fun hNo => hENe <| by
                rw [hEMask, hCmpE, hGrp128, hEmptyEq]
                refine (matchEmptyMask16_eq_zero_iff hGrpLen).mpr fun l hl => ?_
                rw [hGrpByte l hl]
                exact fun he => hNo ⟨l, hl, he⟩
            have hMiss : assocLookup key m = none :=
              lookup16_miss_sound hInvOrig hRef hHasEmp (fun s hs l hl hnp v => by
                by_cases hlt : s < step
                · exact hNoPrev s hlt l hl hnp v
                · have heq : s = step := by omega
                  subst heq; exact hNoCur l hl hnp v)
            have hEraseSame : cliMapErase key m = m := cliMapErase_of_lookup_none hMiss
            simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            dsimp only [PostB, Post]
            refine X86.Entails.trans ?_ (X86.bupd_intro _)
            refine sepExists3_dep 0#64 (BitVec.ofNat 64 pos) entries ⟨rfl, rfl, by omega, by simp [hMiss]⟩ ?_
            refine X86.Entails.trans (by dsimp only [FullHdr]; sep_perm : _ ⊢
              RoHdr ∗ X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
              X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗
              TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs) ?_
            exact hPackAny h.growthLeft h.items entries rfl hInvOrig (by rwa [hEraseSame])
          · rename_i hCondF
            simp only [L2.cmpPredInvert, evalCmpPred] at hCondF
            have hE0 : eMask = 0#64 := Classical.byContradiction fun hne =>
              hCondF ((mask16_trunc32_ne_zero_iff hEMaskLt).mpr hne)
            have hStepLt : step < sEmpty := by
              by_cases heq : step = sEmpty
              · exfalso
                have h0 : _root_.X86.computePmovmskbAux
                    (_root_.X86.computePackedInt (.pcmpeq .b8) (AsmCore.word128OfBytesLE grpBs 0)
                      (broadcastByte16 Pure.TAG_EMPTY)) 16 0#64 = 0#64 := by
                  rw [← hEmptyEq, ← hGrp128, ← hCmpE, ← hEMask]
                  exact hE0
                have hall := (matchEmptyMask16_eq_zero_iff hGrpLen).mp h0
                have hEmp := hall lEmpty hlEmpty16
                rw [hGrpByte lEmpty hlEmpty16] at hEmp
                exact hEmp (by simpa [pos, heq] using hEmptyAtS)
              · omega
            prog_steps_block
            have hNextStride : BitVec.ofNat 64 (16 * step) + 16#64 = BitVec.ofNat 64 (16 * (step + 1)) := by
              rw [show 16 * (step + 1) = 16 * step + 16 by omega, BitVec.ofNat_add]
            rw [hNextStride]
            exact hContNext hStepLt fun s hs l hl hnp v => by
              by_cases hlt : s < step
              · exact hNoPrev s hlt l hl hnp v
              · have heq : s = step := by omega
                subst heq; exact hNoCur l hl hnp v
        -- Inner match loop (Blocks 2 & 3)
        have hInner : ∀ (fuel : Nat) (maskVal : BitVec 64),
            maskVal.toNat ≤ fuel →
            maskVal ≠ 0#64 → maskVal.toNat < 2 ^ 16 →
            (∀ l < 16, maskVal.getLsbD l = true → groupLaneByte16 entries pos l = Pure.h2Tag key) →
            (∀ l < 16, groupLaneByte16 entries pos l = Pure.h2Tag key → maskVal.getLsbD l = false →
              ∀ v, entries[(pos + l) % buckets]? ≠ some (.full key v)) →
            FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_removeCert.toMidFn.fn ab
                PostB PostB (fun o _ => runCfg.onExit o) 2
                [.int .w64 0#64, .int .w64 h.ctrl, .int .w64 (BitVec.ofNat 64 pos),
                 .int .w64 maskVal, .int .w64 key, .int .w64 p, .int .w64 h.bucketMask,
                 .int .w64 (BitVec.ofNat 64 (16 * step)),
                 .v128 bcastVec, .v128 emptyVec, .v128 grp128] := by
          intro fuel
          induction fuel with
          | zero =>
            intro mv hle hne _ _ _
            exfalso; apply hne; apply BitVec.eq_of_toNat_eq; simp; omega
          | succ fuel' ihIn =>
            intro mv hle hne hlt16 hSub hChecked
            obtain ⟨hLane16, hMvLane, _⟩ := bvCtz_mask16_spec hne hlt16
            let lane := bvCtz (mv.truncate 32)
            have hLaneTag : groupLaneByte16 entries pos lane = Pure.h2Tag key :=
              hSub lane hLane16 hMvLane
            obtain ⟨_, k', v', hSlotFull⟩ := entry_full_of_groupLaneByte16_eq_h2Tag hEmptyEntries hLaneTag
            let idx := (pos + lane) % buckets
            have hIdxLt : idx < buckets := Nat.mod_lt _ hPosB
            have hIdxEq : (((BitVec.ofNat 32 lane).zeroExtend 64 + BitVec.ofNat 64 pos) &&& h.bucketMask) =
                BitVec.ofNat 64 idx := by
              have hL : (BitVec.ofNat 32 lane).zeroExtend 64 = BitVec.ofNat 64 lane := by
                apply BitVec.eq_of_toNat_eq
                have h16_32 : 2 ^ 16 < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
                have h16_64 : 2 ^ 16 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
                have hpow16 : 2 ^ 16 = 65536 := by decide
                simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                rw [Nat.mod_eq_of_lt (by omega : lane < 2 ^ 32),
                    Nat.mod_eq_of_lt (by omega : lane < 2 ^ 64)]
              rw [hL, BitVec.add_comm, hMask]
              have hEq2 := bucket_idx_x86_eq hk2 hk30 (by rw [← hLenK]; exact hPosLt) hLane16
              simpa [buckets, hLenK, idx] using hEq2
            have hKeyAddr : (h.ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff0#64 =
                bucketSlotAddr h.ctrl idx :=
              bucketSlotAddr_x86_key h.ctrl (by omega)
            have hFocus : FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
                X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') ∗
                (X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') -∗
                  (FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs)) := by
              have hSlot := tableBucketsOwn_focus_ro h.ctrl entries hIdxLt
              rw [hSlotFull] at hSlot
              dsimp only [BucketSlotOwn] at hSlot
              refine X86.Entails.trans (by sep_perm : _ ⊢
                TableBucketsOwn h.ctrl entries ∗ (FullHdr ∗ X86.ptsTo h.ctrl .full mbs)) ?_
              refine X86.Entails.trans (X86.sepConj_mono_left _ hSlot) ?_
              conv => lhs; rw [X86.sepConj_assoc]
              refine X86.sepConj_mono_right _ ?_
              refine X86.sepImp_intro ?_
              refine X86.Entails.trans (by sep_perm : _ ⊢
                ((X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') -∗
                  TableBucketsOwn h.ctrl entries) ∗
                 X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v')) ∗
                (FullHdr ∗ X86.ptsTo h.ctrl .full mbs)) ?_
              refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepImp_elim X86.Entails.rfl)) ?_
              sep_perm
            refine X86.Entails.trans hFocus ?_
            prog_enter
            repeat prog_pure
            refine ProofLib.V4.Tactics.wpOps_assert_erased (A := A) (by
              simp only [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
                List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                ↓reduceDIte, W.bits]
              have hNe32 := (mask16_trunc32_ne_zero_iff hlt16).mpr hne
              rwa [BitVec.and_self] at hNe32) ?_
            prog_steps_block
            simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte]
            refine wpOps_load_slice_erased (A := A) (w := .w64)
              (base := bucketSlotAddr h.ctrl idx) (dq := .full)
              (bs := AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') (off := 0)
              (by
                simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
                  Val.as64, BitVec.add_zero]
                simpa [W.bits, lane, hIdxEq] using hKeyAddr)
              (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
            rw [val_decodeLE_w64_leBytes64_fst]
            change (X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') ∗
              (X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') -∗
                (FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs))) ⊢ _
            refine X86.Entails.trans (by sep_perm : _ ⊢
              ((X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') -∗
                (FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs)) ∗
               X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v'))) ?_
            refine X86.Entails.trans (X86.sepImp_elim X86.Entails.rfl) ?_
            prog_steps_block
            split
            · rename_i hHit
              simp only [beq_iff_eq] at hHit
              rw [show BitVec.zeroExtend W.w64.bits (BitVec.ofNat W.w32.bits (bvCtz (BitVec.truncate W.w32.bits mv))) +
                  BitVec.ofNat 64 pos &&& h.bucketMask = BitVec.ofNat 64 idx from by
                simpa [W.bits, lane] using hIdxEq]
              refine X86.Entails.trans (by dsimp only [FullHdr]; sep_perm : _ ⊢
                RoHdr ∗ X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
                X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items) ∗
                TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs) ?_
              exact hEraseHit idx hIdxLt v' (by simpa [hHit] using hSlotFull)
            · rename_i hMissKey
              simp only [beq_iff_eq] at hMissKey
              have hHit : k' ≠ key := fun h => hMissKey (by simp [h])
              prog_steps_block
              obtain ⟨hLtMv, hMv'16, hMv'Bits⟩ := blsr_mask16_spec hne hlt16
              let mv' : BitVec 64 :=
                ((((mv + 0xffffffffffffffff#64).truncate 16) &&& (mv.truncate 16)).zeroExtend 32).zeroExtend 64
              split
              · rename_i hCondT
                simp only [L2.cmpPredInvert, evalCmpPred, W.bits] at hCondT
                have hMv'Ne : mv' ≠ 0#64 := (blsr_x86_cond_iff mv).mp hCondT
                have hArgEq :
                    BitVec.zeroExtend W.w64.bits
                      (BitVec.truncate W.w32.bits
                        (bvInsertBits 0 16
                          (BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits (mv + 0xffffffffffffffff#64)))
                          (BitVec.zeroExtend W.w64.bits
                            (BitVec.truncate W.w16.bits (BitVec.truncate W.w32.bits (mv + 0xffffffffffffffff#64)) &&&
                              BitVec.truncate W.w16.bits mv)))) = mv' := by
                  simpa [W.bits, mv'] using blsr_x86_next_eq hne hlt16
                rw [hArgEq]
                refine ihIn mv' (by dsimp only [mv']; omega) hMv'Ne hMv'16
                  (fun l hl hb => by
                    rw [hMv'Bits l hl] at hb
                    by_cases hll : l = lane
                    · simp [lane, hll] at hb
                    · simp only [show l ≠ bvCtz (mv.truncate 32) from hll, ↓reduceIte] at hb
                      exact hSub l hl hb)
                  (fun l hl hTag hBitF v hGet => by
                    rw [hMv'Bits l hl] at hBitF
                    by_cases hll : l = lane
                    · subst hll
                      rw [List.getElem?_eq_getElem hIdxLt, hSlotFull] at hGet
                      cases hGet; exact hHit rfl
                    · simp only [show l ≠ bvCtz (mv.truncate 32) from hll, ↓reduceIte] at hBitF
                      exact hChecked l hl hTag hBitF v hGet)
              · rename_i hCondF
                simp only [L2.cmpPredInvert, evalCmpPred, W.bits] at hCondF
                have hMv'0 : mv' = 0#64 := Classical.byContradiction fun hne' =>
                  hCondF ((blsr_x86_cond_iff mv).mpr hne')
                prog_steps_block
                refine hBlk5 fun l hl hnp v hGet => ?_
                have hTag : groupLaneByte16 entries pos l = Pure.h2Tag key := by
                  unfold groupLaneByte16
                  simp only [show ¬(entries.length < 16 ∧ entries.length ≤ pos + l ∧ pos + l < 16) from hnp,
                    ↓reduceIte, show entries[(pos + l) % entries.length]? = some (.full key v) from hGet,
                    Option.map_some, Option.getD_some, Pure.BucketEntry.ctrlByte]
                by_cases hll : l = lane
                · subst hll
                  rw [List.getElem?_eq_getElem hIdxLt, hSlotFull] at hGet
                  cases hGet; exact hHit rfl
                · have hBitF : mv.getLsbD l = false := by
                    have h0b := congrArg (fun u : BitVec 64 => u.getLsbD l) hMv'0
                    rw [hMv'Bits l hl, ite_eq_right (fun h => False.elim (hll h))] at h0b
                    simpa using h0b
                  exact hChecked l hl hTag hBitF v hGet
        -- Step Block 1 (load 16-byte group, `pcmpeqb`, `pmovmskb`, dispatch to Block 5 or Block 2)
        prog_steps_block
        simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte]
        refine X86.Entails.trans (by sep_perm :
          FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
          X86.ptsTo h.ctrl .full mbs ∗ (FullHdr ∗ TableBucketsOwn h.ctrl entries)) ?_
        refine wpOps_load_slice_erased (A := A) (w := .w128)
          (base := h.ctrl) (dq := .full) (bs := mbs) (off := pos)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
              Val.as64, hPosEq, pos])
          (by rw [hmbsLen]; simp [MemW.bytes]; omega) ?_
        change (X86.ptsTo h.ctrl .full mbs ∗ (FullHdr ∗ TableBucketsOwn h.ctrl entries)) ⊢ _
        refine X86.Entails.trans (by sep_perm : _ ⊢
          FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs) ?_
        have hDecGrp : Val.decodeLE .w128 ((mbs.drop pos).take MemW.w128.bytes) = .v128 grp128 := by
          simp only [Val.decodeLE, MemW.bytes, hGrp128, grpBs]
        rw [hDecGrp]
        suffices hGenM : ∀ (cmpMatch : BitVec 128) (mMask : BitVec 64),
            cmpMatch = _root_.X86.computePackedInt (.pcmpeq .b8) grp128 bcastVec →
            mMask = _root_.X86.computePmovmskbAux cmpMatch 16 0#64 →
            FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢ _ by
          exact hGenM _ _ rfl rfl
        intro cmpMatch mMask hCmpM hMMask
        refine wpOps_isaRaw_eval (A := A) (vs := [.v128 grp128, .v128 bcastVec]) (out := .v128 cmpMatch)
          rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.v128 x]) hCmpM.symm)) ?_
        refine wpOps_isaRaw_eval (A := A) (vs := [.v128 cmpMatch]) (out := .int .w64 mMask)
          rfl rfl (fun _ hr _ => hr.trans (congrArg (fun x => [Val.int .w64 x]) hMMask.symm)) ?_
        prog_steps_block
        have hMMaskLt : mMask.toNat < 2 ^ 16 := by rw [hMMask]; exact pmovmskb_lt_65536 _
        by_cases hM0 : mMask = 0#64
        · have hCond : ((mMask.truncate 32 &&& mMask.truncate 32) == 0#32) = true :=
            (mask16_trunc32_and_self_eq_zero_iff hMMaskLt).mpr hM0
          rw [hCond]; simp only [↓reduceIte, hPosEq]
          refine hBlk5 fun l hl hnp v hGet => ?_
          have hTag : groupLaneByte16 entries pos l = Pure.h2Tag key := by
            unfold groupLaneByte16
            simp only [show ¬(entries.length < 16 ∧ entries.length ≤ pos + l ∧ pos + l < 16) from hnp,
              ↓reduceIte, show entries[(pos + l) % entries.length]? = some (.full key v) from hGet,
              Option.map_some, Option.getD_some, Pure.BucketEntry.ctrlByte]
          have hb := congrArg (fun u : BitVec 64 => u.getLsbD l) hM0
          rw [hMMask, hCmpM, hGrp128, hBcastEq, matchByteMask16_getLsbD hGrpLen (Pure.h2Tag key) (by omega)] at hb
          simp only [hl, ↓reduceDIte, hGrpByte l hl, hTag] at hb
          simp at hb
        · have hCondF : ((mMask.truncate 32 &&& mMask.truncate 32) == 0#32) = false := by
            cases hc : ((mMask.truncate 32 &&& mMask.truncate 32) == 0#32)
            · rfl
            · exact False.elim (hM0 ((mask16_trunc32_and_self_eq_zero_iff hMMaskLt).mp hc))
          rw [hCondF]; simp only [Bool.false_eq_true, ↓reduceIte, hPosEq]
          refine hInner mMask.toNat mMask (Nat.le_refl _) hM0 hMMaskLt
            (fun l hl hb => by
              rw [hMMask, hCmpM, hGrp128, hBcastEq, matchByteMask16_getLsbD hGrpLen (Pure.h2Tag key) (by omega)] at hb
              simp only [hl, ↓reduceDIte, hGrpByte l hl] at hb
              exact beq_iff_eq.mp hb)
            (fun l hl hTag hb => by
              rw [hMMask, hCmpM, hGrp128, hBcastEq, matchByteMask16_getLsbD hGrpLen (Pure.h2Tag key) (by omega)] at hb
              simp only [hl, ↓reduceDIte, hGrpByte l hl, hTag] at hb
              simp at hb)
      -- Outer induction on `rem = sEmpty - step`
      have hOuter : ∀ (rem step : Nat) (rdxVal : BitVec 64),
          step + rem = sEmpty →
          (rdxVal &&& h.bucketMask) = BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash key) buckets step) →
          (∀ s < step, ∀ l < 16,
            ¬ isPadLane16 buckets (probeGroupPos16 (Pure.fxHash key) buckets s) l →
            ∀ v, entries[(probeGroupPos16 (Pure.fxHash key) buckets s + l) % buckets]? ≠ some (.full key v)) →
          FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
            wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_removeCert.toMidFn.fn ab
              PostB PostB (fun o _ => runCfg.onExit o) 1
              [.int .w64 0#64, .int .w64 h.ctrl, .int .w64 rdxVal, .int .w64 key,
               .int .w64 p, .int .w64 h.bucketMask, .int .w64 (BitVec.ofNat 64 (16 * step)),
               .v128 bcastVec, .v128 emptyVec] := by
        intro rem
        induction rem with
        | zero =>
          intro step rdxVal hSum hPosEq hNoPrev
          exact hOneGroup step rdxVal (by omega) hPosEq hNoPrev (fun hLt _ => by omega)
        | succ rem' ihOut =>
          intro step rdxVal hSum hPosEq hNoPrev
          exact hOneGroup step rdxVal (by omega) hPosEq hNoPrev fun hLt hNoUpTo =>
            ihOut (step + 1) _ (by omega) (by
              rw [hMask, show buckets = 2 ^ kPow from hLenK]
              exact probeGroupPos16_succ_bv (Pure.fxHash key) hk2 hk30 (by rw [← hLenK]; omega))
              hNoUpTo
      have hPos0 : (Pure.fxHash key &&& h.bucketMask) =
          BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash key) buckets 0) := by
        apply BitVec.eq_of_toNat_eq
        rw [hMask, show buckets = 2 ^ kPow from hLenK, probeGroupPos16_zero (Pure.fxHash key) (by omega)]
        have hlt : probeGroupPos16 (Pure.fxHash key) (2 ^ kPow) 0 < 2 ^ 64 := by
          have := probeGroupPos16_lt (Pure.fxHash key) (Nat.pow_pos (n := kPow) (a := 2) (by omega)) 0
          have h30_64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      refine X86.Entails.trans (by dsimp only [FullHdr]; sep_perm : _ ⊢
        FullHdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs) ?_
      exact hOuter sEmpty 0 (Pure.fxHash key) (by omega) hPos0 (fun _ hlt => by omega)
  · exact X86.pure_elim False.elim

end

end CaseStudies.Hashbrown.X86
