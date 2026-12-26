/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.MapSpecs
import CaseStudies.Hashbrown.Generated.X86.HbGetRemoveCerts
import CaseStudies.Hashbrown.Proofs.X86.Probe16
import ProofLib.X86.Program.Tiers

/-!
# ProofLib V5 Machine-Code Proof of `hashbrown_get` (x86-64 SSE2 16-Byte Groups)

Proves `hbGet_fnSpecAt` directly over the kernel-verified `hashbrown_getCert`
(`HbGetRemoveCerts`), returning `(rax = 1, rdx = v)` on key hit and `(rax = 0, _)` on miss.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering CaseStudies.Hashbrown.Generated.X86.HbGetRemoveCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

private theorem wpOps_isaRaw_eval {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {rid : RawId} {eff : RawEffect} {timing : RawTiming} {retTy : Ty}
    {args : List VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P : Prop_} {vs : List Val} {out : Val}
    (hTab : A.rawTable rid = some (eff, timing, [retTy]))
    (hArgs : envGetList env args = vs)
    (hRelUniq : ∀ outs, A.rawRel cfg rid vs outs → outs.length = 1 → outs = [out])
    (hCont : A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit rest (out :: env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.isaRaw rid args :: rest) env k) :=
  wpOps_isaRaw_det_erased (A := A) hTab (fun outs hr hl => hRelUniq outs (hArgs ▸ hr) hl) hCont

private theorem trunc8_zext64_trunc32 (x : BitVec 64) :
    ((x.truncate 32).zeroExtend 64).truncate 8 = x.truncate 8 := by
  bv_omega

private theorem word64OfBytesLE_leBytes64 (w : BitVec 64) :
    AsmCore.word64OfBytesLE (AsmCore.leBytes64 w) 0 = w := by
  simp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
    AsmCore.leBytes64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split <;> (try split) <;> (try split) <;> (try split)
  all_goals
    rw [decide_eq_true (by omega)]
    simp only [Bool.true_and]
    exact congrArg w.getLsbD (by omega)

private theorem val_decodeLE_w64_leBytes64_fst (k' v' : BitVec 64) :
    Val.decodeLE .w64 (((AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v').drop 0).take MemW.w64.bytes) =
      .int .w64 k' := by
  simp only [List.drop_zero, MemW.bytes, Val.decodeLE,
    List.take_left' (show (AsmCore.leBytes64 k').length = 8 by simp [AsmCore.leBytes64]),
    word64OfBytesLE_leBytes64]

private theorem val_decodeLE_w64_leBytes64_snd (k' v' : BitVec 64) :
    Val.decodeLE .w64 (((AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v').drop 8).take MemW.w64.bytes) =
      .int .w64 v' := by
  have hkLen : (AsmCore.leBytes64 k').length = 8 := by simp [AsmCore.leBytes64]
  have hvLen : (AsmCore.leBytes64 v').length = 8 := by simp [AsmCore.leBytes64]
  simp only [MemW.bytes, Val.decodeLE, List.drop_append, hkLen, Nat.sub_self, List.drop_zero,
    List.drop_of_length_le (Nat.le_of_eq hkLen), List.nil_append,
    List.take_of_length_le (Nat.le_of_eq hvLen), word64OfBytesLE_leBytes64]

private theorem blsr_x86_next_eq {mv : BitVec 64} (hne : mv ≠ 0#64) (hlt16 : mv.toNat < 2 ^ 16) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (bvInsertBits 0 16
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (mv + 0xffffffffffffffff#64)))
          (BitVec.zeroExtend 64
            (BitVec.truncate 16 (BitVec.truncate 32 (mv + 0xffffffffffffffff#64)) &&&
              BitVec.truncate 16 mv)))) =
    BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 (BitVec.truncate 16 (mv + 0xffffffffffffffff#64) &&& BitVec.truncate 16 mv)) := by
  have h16 : (mv + 0xffffffffffffffff#64).toNat < 2 ^ 16 := by
    have hPos : 0 < mv.toNat := by
      rcases Nat.eq_zero_or_pos mv.toNat with h0 | hp
      · exact False.elim (hne (BitVec.eq_of_toNat_eq (by simpa using h0)))
      · exact hp
    have h64 : (mv + 0xffffffffffffffff#64).toNat = mv.toNat - 1 := by bv_omega
    omega
  have hEq16 : mv + 0xffffffffffffffff#64 = ((mv + 0xffffffffffffffff#64).truncate 16).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have h16_64 : 2 ^ 16 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h16, Nat.mod_eq_of_lt (Nat.lt_trans h16 h16_64)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [bvInsertBits, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hi, decide_true, Bool.true_and, Nat.sub_zero]
  by_cases hi16 : i < 16
  · have hi32 : i < 32 := by omega
    have hMask : (65535#64).getLsbD i = true := by revert i hi16; decide
    simp [hi16, hi32, hMask]
  · have hHi0 : (mv + 0xffffffffffffffff#64).getLsbD i = false := by
      rw [hEq16]; simp [BitVec.getLsbD_setWidth, hi16]
    by_cases hi32 : i < 32
    · simp [hi16, hi32, hHi0]
    · simp [hi16, hi32]

private theorem blsr_x86_cond_iff (mv : BitVec 64) :
    ((BitVec.truncate 16 (BitVec.truncate 32 (mv + 0xffffffffffffffff#64)) &&&
        BitVec.truncate 16 mv) != 0#16) = true ↔
    BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 (BitVec.truncate 16 (mv + 0xffffffffffffffff#64) &&& BitVec.truncate 16 mv)) ≠ 0#64 := by
  have hT : BitVec.truncate 16 (BitVec.truncate 32 (mv + 0xffffffffffffffff#64)) =
      BitVec.truncate 16 (mv + 0xffffffffffffffff#64) := by bv_omega
  rw [hT, bne_iff_ne]
  constructor
  · intro hne h0; apply hne
    have := congrArg (BitVec.truncate 16) h0
    simpa [BitVec.truncate, BitVec.zeroExtend] using this
  · intro hne h0; apply hne
    rw [h0]; rfl

private theorem sepExists2_intro_pure {α β : Type} {P R : X86.SepProp} {Q : α → β → Prop}
    (a : α) (b : β) (hQ : Q a b) (hR : P ⊢ R) : P ⊢ ∃ₛ x, ∃ₛ y, ⌜Q x y⌝ ∗ R :=
  X86.Entails.trans (X86.pure_sepConj_intro_left hQ hR)
    (X86.Entails.trans (X86.sepExists_intro (fun y => ⌜Q a y⌝ ∗ R) b)
      (X86.sepExists_intro (fun x => ∃ₛ y, ⌜Q x y⌝ ∗ R) a))

private theorem mask16_trunc32_and_self_eq_zero_iff {m : BitVec 64} (hm16 : m.toNat < 2 ^ 16) :
    ((m.truncate 32 &&& m.truncate 32) == 0#32) = true ↔ m = 0#64 := by
  rw [BitVec.and_self, beq_iff_eq]
  constructor
  · intro h0
    apply BitVec.eq_of_toNat_eq
    have h32 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h32
    have h16_32 : 2 ^ 16 < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hm16 h16_32)] at h32
    simpa using h32
  · intro h0; subst h0; rfl

private theorem mask16_trunc32_ne_zero_iff {m : BitVec 64} (hm16 : m.toNat < 2 ^ 16) :
    ((m.truncate 32 &&& m.truncate 32) != 0#32) = true ↔ m ≠ 0#64 := by
  rw [bne_iff_ne, ne_eq, ← beq_iff_eq]
  constructor
  · intro hne h0; exact hne ((mask16_trunc32_and_self_eq_zero_iff hm16).mpr h0)
  · intro hne h0; exact hne ((mask16_trunc32_and_self_eq_zero_iff hm16).mp h0)

public section

set_option maxRecDepth 4000 in
/-- Whole-atom ProofLib V5 proof of `hashbrown_get`. -/
theorem hbGet_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (block : BitVec 64 → Nat → X86.SepProp) (mapPtr k : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap)
    (hCode : ctx ⊢ CodeAtomLoaded hbGetAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.atomAddr hbGetAtom.id) ctx
      (hbGetFnSpec block mapPtr k entries m tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun _ => pl.atomAddr hbGetAtom.id
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance
      stackOf := fun _ => 0, tls := tls }
  let P : MidProg := MidProg.empty.add 0 hashbrown_getCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env :=
    x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_cert_sysv6Ret2Cc
      (fun _ _ _ _ => hashbrown_getLowerCert (calleeStack := env.stackOf)
        (X86AtomEnvExtOk.leaf (cert := hashbrown_getCert) hCode rfl rfl hNoExt))
  let typedSpec : V4CallSpec X86.SepProp :=
    { cc := ccSysv6Ret2
      pre := fun args => match args with
        | [.int .w64 p, .int .w64 key, .int .w64 _, _, _, _] =>
          ⌜p = mapPtr ∧ key = k⌝ ∗ U64MapOwn block mapPtr entries m
        | _ => ⌜False⌝
      post := (hbGetV4Spec block mapPtr k entries m).post }
  suffices hTyped : FnSpecAt runCfg (env.symAddr 0) env.ctx (env.mkFnSpec .erased 0 sysv6Ret2Cc typedSpec) by
    intro rb retAddr cap hsp hdf hcap
    exact hTyped rb retAddr cap hsp hdf hcap
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_cert_sysv6Ret2Cc fun args => ?_
  dsimp only [typedSpec]; split
  · rename_i p key rdxVal a3 a4 a5
    refine X86.pure_sepConj_elim_left fun ⟨hp, hkey⟩ => ?_; subst hp; subst hkey
    let Post : List Val → X86.SepProp := fun rets =>
      ∃ₛ tag val : BitVec 64,
        ⌜rets = [.int .w64 tag, .int .w64 val] ∧
          match assocLookup key m with
          | none => tag = 0#64
          | some v => tag = 1#64 ∧ val = v⌝ ∗
        U64MapOwn block p entries m
    change U64MapOwn block p entries m ⊢
      wpProgCall x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o) 0 ccSysv6Ret2
        [.int .w64 p, .int .w64 key, .int .w64 rdxVal, a3, a4, a5] Post
    conv => lhs; unfold U64MapOwn
    refine X86.sepExists_elim fun h => ?_
    refine X86.pure_sepConj_elim_left fun ⟨hNe, hAl, hBd, hInv, hRef⟩ => ?_
    by_cases hZero : h.items = 0#64
    · -- Fast path: `items = 0`, so `m = []` and `assocLookup key m = none`
      have hmNil : m = [] := SwissTableInv16_clear_empty_items (by simpa [hZero] using hInv) hRef
      refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
      conv => lhs; simp only [rawMapHdrOwn, X86.ptsToU64]
      prog_steps_block
      rw [hZero]; simp only [beq_self_eq_true, ↓reduceIte]
      prog_steps_block
      prog_steps_block
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      dsimp only [Post]
      refine sepExists2_intro_pure 0#64 rdxVal ⟨rfl, by simp [hmNil, assocLookup]⟩ ?_
      unfold U64MapOwn rawMapHdrOwn X86.ptsToU64
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ h)
      refine X86.pure_sepConj_intro_left ⟨hNe, hAl, hBd, hInv, hRef⟩ ?_
      rw [hZero]; sep_perm
    · -- Non-empty path: `items ≠ 0`, so `entries ≠ []` (`buckets = 2^k ≥ 4`)
      have hNeNil : entries ≠ [] := fun hNil => by
        have ⟨_, hi0⟩ := SwissTableInv16_items_zero_of_empty hInv hNil
        exact hZero (BitVec.eq_of_toNat_eq (by simpa using hi0))
      have hIsEmptyF : entries.isEmpty = false := by
        cases entries with | nil => exact False.elim (hNeNil rfl) | cons _ _ => rfl
      have hInvOrig := hInv
      rcases hInv with ⟨hNil, _, _⟩ | ⟨kPow, hk2, hk30, hLenK, _, _, _, _⟩
      · exact False.elim (hNeNil hNil)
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
        (⌜h.bucketMask = BitVec.ofNat 64 (buckets - 1) ∧
          allocBase ≠ 0#64 ∧ allocBase.toNat % 16 = 0 ∧
          h.ctrl.toNat = allocBase.toNat + 16 * buckets ∧
          allocBase.toNat + req ≤ X86.X86_USER_VA_LIMIT.toNat ∧
          allocBase.toNat + req ≤ 2 ^ 64⌝ ∗
         (rawMapHdrOwn p .full h ∗ block allocBase req ∗
          TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs))) ?_
      refine X86.pure_sepConj_elim_left fun ⟨hMask, hBaseNe, hBaseAl, hCtrlNat, hVa, hBd64⟩ => ?_
      refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
      conv => lhs; simp only [rawMapHdrOwn, X86.ptsToU64]
      prog_steps_block
      have hItemsNe : (h.items == 0#64) = false := beq_eq_false_iff_ne.mpr hZero
      rw [hItemsNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      let A := progArch x86V4Arch .erased P env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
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
          block allocBase req ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢ _ by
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
      suffices hWithHdr : ∀ (HdrOwn : X86.SepProp),
          (HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢ U64MapOwn block p entries m) →
          HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
            wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_getCert.toMidFn.fn ab
              Post Post (fun o _ => runCfg.onExit o) 2
              [.int .w64 0#64, .int .w64 (Pure.fxHash key), .int .w64 h.ctrl, .int .w64 key,
               .int .w64 h.bucketMask, .int .w64 0#64, .v128 bcastVec, .v128 emptyVec] by
        let hdr :=
          (X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
           X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
           X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
           X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items)) ∗
          block allocBase req
        have hPack :
            (X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
             X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
             X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
             X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items)) ∗
            block allocBase req ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
            hdr ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs := by
          dsimp only [hdr]; sep_perm
        refine X86.Entails.trans hPack (hWithHdr hdr ?_)
        unfold U64MapOwn
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ h)
        refine X86.pure_sepConj_intro_left ⟨hNe, hAl, hBd, hInvOrig, hRef⟩ ?_
        simp only [rawMapHdrOwn, X86.ptsToU64, TableBackingOwn, hIsEmptyF, Bool.false_eq_true, ↓reduceIte]
        dsimp only [hdr]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          ((X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl) ∗
            X86.ptsTo (p + 8#64) .full (AsmCore.leBytes64 h.bucketMask) ∗
            X86.ptsTo (p + 16#64) .full (AsmCore.leBytes64 h.growthLeft) ∗
            X86.ptsTo (p + 24#64) .full (AsmCore.leBytes64 h.items)) ∗
           (block allocBase req ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs))) ?_
        refine X86.sepConj_mono_right _ ?_
        exact X86.pure_sepConj_intro_left ⟨hMask, hBaseNe, hBaseAl, hCtrlNat, hVa, hBd64⟩ X86.Entails.rfl
      intro HdrOwn hRestore
      obtain ⟨sEmpty, hsEmptyLt, lEmpty, hlEmpty16, hEmptyAtS⟩ :=
        SwissTableInv16_first_empty_group hInvOrig hNeNil (Pure.fxHash key)
      have hOneGroup : ∀ (step : Nat) (rcxVal : BitVec 64),
          step ≤ sEmpty →
          (rcxVal &&& h.bucketMask) = BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash key) buckets step) →
          (∀ s < step, ∀ l < 16,
            ¬ isPadLane16 buckets (probeGroupPos16 (Pure.fxHash key) buckets s) l →
            ∀ v, entries[(probeGroupPos16 (Pure.fxHash key) buckets s + l) % buckets]? ≠ some (.full key v)) →
          (∀ (hNextLt : step < sEmpty)
            (hNoUpTo : ∀ s < step + 1, ∀ l < 16,
              ¬ isPadLane16 buckets (probeGroupPos16 (Pure.fxHash key) buckets s) l →
              ∀ v, entries[(probeGroupPos16 (Pure.fxHash key) buckets s + l) % buckets]? ≠ some (.full key v)),
            HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_getCert.toMidFn.fn ab
                Post Post (fun o _ => runCfg.onExit o) 2
                [.int .w64 0#64,
                 .int .w64 ((BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash key) buckets step) +
                    BitVec.ofNat 64 (16 * step)) + 16#64),
                 .int .w64 h.ctrl, .int .w64 key, .int .w64 h.bucketMask,
                 .int .w64 (BitVec.ofNat 64 (16 * (step + 1))),
                 .v128 bcastVec, .v128 emptyVec]) →
          HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
            wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_getCert.toMidFn.fn ab
              Post Post (fun o _ => runCfg.onExit o) 2
              [.int .w64 0#64, .int .w64 rcxVal, .int .w64 h.ctrl, .int .w64 key,
               .int .w64 h.bucketMask, .int .w64 (BitVec.ofNat 64 (16 * step)),
               .v128 bcastVec, .v128 emptyVec] := by
        intro step rcxVal hStepLe hPosEq hNoPrev hContNext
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
            HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_getCert.toMidFn.fn ab
                Post Post (fun o _ => runCfg.onExit o) 2
                [.int .w64 0#64, .int .w64 rcxVal, .int .w64 h.ctrl, .int .w64 key,
                 .int .w64 h.bucketMask, .int .w64 (BitVec.ofNat 64 (16 * step)),
                 .v128 bcastVec, .v128 emptyVec] by
          exact hGen _ rfl
        intro grp128 hGrp128
        -- Block 6 (empty check)
        have hBlk6 :
            (∀ l < 16, ¬ isPadLane16 buckets pos l →
              ∀ v, entries[(pos + l) % buckets]? ≠ some (.full key v)) →
            HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_getCert.toMidFn.fn ab
                Post Post (fun o _ => runCfg.onExit o) 6
                [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 pos), .int .w64 h.ctrl, .int .w64 key,
                 .int .w64 h.bucketMask, .int .w64 (BitVec.ofNat 64 (16 * step)),
                 .v128 bcastVec, .v128 emptyVec, .v128 grp128] := by
          intro hNoCur
          prog_steps_block
          suffices hGenE : ∀ (cmpEmpty : BitVec 128) (eMask : BitVec 64),
              cmpEmpty = _root_.X86.computePackedInt (.pcmpeq .b8) grp128 emptyVec →
              eMask = _root_.X86.computePmovmskbAux cmpEmpty 16 0#64 →
              HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢ _ by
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
            dsimp only [Post]
            refine sepExists2_intro_pure 0#64 _ ⟨rfl, by simp [hMiss]⟩ hRestore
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
        -- Inner match loop (Blocks 3 & 4)
        have hInner : ∀ (fuel : Nat) (maskVal : BitVec 64),
            maskVal.toNat ≤ fuel →
            maskVal ≠ 0#64 → maskVal.toNat < 2 ^ 16 →
            (∀ l < 16, maskVal.getLsbD l = true → groupLaneByte16 entries pos l = Pure.h2Tag key) →
            (∀ l < 16, groupLaneByte16 entries pos l = Pure.h2Tag key → maskVal.getLsbD l = false →
              ∀ v, entries[(pos + l) % buckets]? ≠ some (.full key v)) →
            HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
              wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_getCert.toMidFn.fn ab
                Post Post (fun o _ => runCfg.onExit o) 3
                [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 pos), .int .w64 h.ctrl, .int .w64 key,
                 .int .w64 h.bucketMask, .int .w64 (BitVec.ofNat 64 (16 * step)),
                 .int .w64 maskVal, .v128 bcastVec, .v128 emptyVec, .v128 grp128] := by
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
            obtain ⟨_, k', v', hSlotFull⟩ := entry_full_of_groupLaneByte16_eq_h2Tag hNeNil hLaneTag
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
            have hValAddr : (h.ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff8#64 =
                bucketSlotAddr h.ctrl idx + 8#64 :=
              bucketSlotAddr_x86_val h.ctrl (by omega)
            have hFocus : HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
                X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') ∗
                (X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') -∗
                  (HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs)) := by
              have hSlot := tableBucketsOwn_focus_ro h.ctrl entries hIdxLt
              rw [hSlotFull] at hSlot
              dsimp only [BucketSlotOwn] at hSlot
              refine X86.Entails.trans (by sep_perm : _ ⊢
                TableBucketsOwn h.ctrl entries ∗ (HdrOwn ∗ X86.ptsTo h.ctrl .full mbs)) ?_
              refine X86.Entails.trans (X86.sepConj_mono_left _ hSlot) ?_
              conv => lhs; rw [X86.sepConj_assoc]
              refine X86.sepConj_mono_right _ ?_
              refine X86.sepImp_intro ?_
              refine X86.Entails.trans (by sep_perm : _ ⊢
                ((X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') -∗
                  TableBucketsOwn h.ctrl entries) ∗
                 X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v')) ∗
                (HdrOwn ∗ X86.ptsTo h.ctrl .full mbs)) ?_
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
            prog_steps_block
            split
            · rename_i hHit
              simp only [beq_iff_eq] at hHit
              have hHitLk : assocLookup key m = some v' :=
                lookup16_hit_sound hRef (by rw [List.getElem?_eq_getElem hIdxLt, hSlotFull, hHit])
              prog_steps_block
              refine wpOps_load_slice_erased (A := A) (w := .w64)
                (base := bucketSlotAddr h.ctrl idx) (dq := .full)
                (bs := AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') (off := 8)
                (by
                  simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
                  simpa [W.bits, lane, hIdxEq] using hValAddr)
                (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
              rw [val_decodeLE_w64_leBytes64_snd]
              change (X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') ∗
                (X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') -∗
                  (HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs))) ⊢ _
              refine X86.Entails.trans (by sep_perm : _ ⊢
                ((X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') -∗
                  (HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs)) ∗
                 X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v'))) ?_
              refine X86.Entails.trans (X86.sepImp_elim X86.Entails.rfl) ?_
              prog_steps_block
              dsimp only [Post]
              refine sepExists2_intro_pure 1#64 v' ⟨rfl, by simp [hHitLk]⟩ hRestore
            · rename_i hMissKey
              simp only [beq_iff_eq] at hMissKey
              have hHit : k' ≠ key := fun h => hMissKey (by simp [h])
              change (X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') ∗
                (X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') -∗
                  (HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs))) ⊢ _
              refine X86.Entails.trans (by sep_perm : _ ⊢
                ((X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v') -∗
                  (HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs)) ∗
                 X86.ptsTo (bucketSlotAddr h.ctrl idx) .full (AsmCore.leBytes64 k' ++ AsmCore.leBytes64 v'))) ?_
              refine X86.Entails.trans (X86.sepImp_elim X86.Entails.rfl) ?_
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
                refine hBlk6 fun l hl hnp v hGet => ?_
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
        -- Step Block 2 (load 16-byte group, `pcmpeqb`, `pmovmskb`, dispatch to Block 6 or Block 3)
        prog_steps_block
        simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte]
        refine X86.Entails.trans (by sep_perm :
          HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
          X86.ptsTo h.ctrl .full mbs ∗ (HdrOwn ∗ TableBucketsOwn h.ctrl entries)) ?_
        refine wpOps_load_slice_erased (A := A) (w := .w128)
          (base := h.ctrl) (dq := .full) (bs := mbs) (off := pos)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
              Val.as64, hPosEq, pos])
          (by rw [hmbsLen]; simp [MemW.bytes]; omega) ?_
        change (X86.ptsTo h.ctrl .full mbs ∗ (HdrOwn ∗ TableBucketsOwn h.ctrl entries)) ⊢ _
        refine X86.Entails.trans (by sep_perm : _ ⊢
          HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs) ?_
        have hDecGrp : Val.decodeLE .w128 ((mbs.drop pos).take MemW.w128.bytes) = .v128 grp128 := by
          simp only [Val.decodeLE, MemW.bytes, hGrp128, grpBs]
        rw [hDecGrp]
        suffices hGenM : ∀ (cmpMatch : BitVec 128) (mMask : BitVec 64),
            cmpMatch = _root_.X86.computePackedInt (.pcmpeq .b8) grp128 bcastVec →
            mMask = _root_.X86.computePmovmskbAux cmpMatch 16 0#64 →
            HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢ _ by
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
          refine hBlk6 fun l hl hnp v hGet => ?_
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
      have hOuter : ∀ (rem step : Nat) (rcxVal : BitVec 64),
          step + rem = sEmpty →
          (rcxVal &&& h.bucketMask) = BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash key) buckets step) →
          (∀ s < step, ∀ l < 16,
            ¬ isPadLane16 buckets (probeGroupPos16 (Pure.fxHash key) buckets s) l →
            ∀ v, entries[(probeGroupPos16 (Pure.fxHash key) buckets s + l) % buckets]? ≠ some (.full key v)) →
          HdrOwn ∗ TableBucketsOwn h.ctrl entries ∗ X86.ptsTo h.ctrl .full mbs ⊢
            wpBlockTerm A .erased env.toV4 env.callCfg hashbrown_getCert.toMidFn.fn ab
              Post Post (fun o _ => runCfg.onExit o) 2
              [.int .w64 0#64, .int .w64 rcxVal, .int .w64 h.ctrl, .int .w64 key,
               .int .w64 h.bucketMask, .int .w64 (BitVec.ofNat 64 (16 * step)),
               .v128 bcastVec, .v128 emptyVec] := by
        intro rem
        induction rem with
        | zero =>
          intro step rcxVal hSum hPosEq hNoPrev
          exact hOneGroup step rcxVal (by omega) hPosEq hNoPrev (fun hLt _ => by omega)
        | succ rem' ihOut =>
          intro step rcxVal hSum hPosEq hNoPrev
          exact hOneGroup step rcxVal (by omega) hPosEq hNoPrev fun hLt hNoUpTo =>
            ihOut (step + 1) _ (by omega) (by
              rw [hMask, show buckets = 2 ^ kPow from hLenK]
              exact probeGroupPos16_succ_bv (Pure.fxHash key) hk2 hk30 (by rw [← hLenK]; omega))
              hNoUpTo
      -- Connect Block 1 -> Block 2 (`step = 0`, `rem = sEmpty`)
      have hPos0 : (Pure.fxHash key &&& h.bucketMask) =
          BitVec.ofNat 64 (probeGroupPos16 (Pure.fxHash key) buckets 0) := by
        apply BitVec.eq_of_toNat_eq
        rw [hMask, show buckets = 2 ^ kPow from hLenK, probeGroupPos16_zero (Pure.fxHash key) (by omega)]
        have hlt : probeGroupPos16 (Pure.fxHash key) (2 ^ kPow) 0 < 2 ^ 64 := by
          have := probeGroupPos16_lt (Pure.fxHash key) (Nat.pow_pos (n := kPow) (a := 2) (by omega)) 0
          have h30_64 : 2 ^ 30 < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      exact hOuter sEmpty 0 (Pure.fxHash key) (by omega) hPos0 (fun _ hlt => by omega)
  · exact X86.pure_elim False.elim

end

end CaseStudies.Hashbrown.X86
