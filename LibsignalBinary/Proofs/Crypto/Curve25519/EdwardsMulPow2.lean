/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.C25519V5EdMulPow2Decomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import ProofLib.Arm64.V5

/-!
# Verification of `EdwardsPoint::mul_by_pow_2` (`EdwardsMulPow2`)

Proves `0-sorry` `AbiCallOk` contract `edwards_mul_by_pow_2_atom_ok` (`LibsignalBinary`)
via ProofLib V5 (`MidProg` / `wpProgCall`) over `GeneratedLean.VDec.C25519V5EdMulPow2Decomp`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToUninit sepExists sepConj_mono_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (EdPoint edAdd fpMul)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Wide Fe51Tight fe51ToFp fe51Bytes fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edwardsMulByPow2Spec iterEdDouble projDoubleSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  ed51Valid_to_proj51Valid completed51_as_proj51_valid completed51_as_ed51_valid
  ptsTo_proj51_fields ptsTo_ed51_fields ptsTo_completed51_fields
  fe51Bytes_ptsTo16_eq proj51Bytes_ptsTo16_eq
  slot_bnd_of_le bupd_uninit
)
open LibsignalBinary.Generated.Crypto (
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom
)
open GeneratedLean.VDec.C25519V5EdMulPow2Decomp (
  c25519EdMulPow2_cc c25519EdMulPow2_ccTable c25519EdMulPow2_hints
  c25519EdMulPow2_l2 c25519EdMulPow2_lowerSoundWith
)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5

private abbrev mulPow2Atom :=
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom

/-- Call-site byte offsets in `EdwardsPoint::mul_by_pow_2`. -/
@[expose] def mulByPow2CallOffsets : List Nat :=
  [0x70, 0x80, 0x90, 0xa0, 0xe0, 0xf0, 0x100, 0x110, 0x120]

private theorem mulPow2_relocs_mem :
    ∀ r ∈ mulPow2Atom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ mulByPow2CallOffsets := by decide

private def mulPow2StackOf : SymId → Nat | 0 => 416 | 1 => 224 | _ => 928

private def mulPow2SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr projDoubleSym
  | 1 => pl.symAddr fe51MulSym
  | _ => pl.atomAddr mulPow2Atom.id

private def projDoubleV4Spec (dst src : BitVec 64) (dIn : Dfrac)
    (p : Proj51Point) (Q : EdPoint) : V4CallSpec SepProp :=
  v4SpecExact 1 [.int .w64 src, .int .w64 dst]
    (⌜Proj51Valid p Q ∧ dst.toNat + 160 ≤ 2 ^ 64 ∧ src.toNat + 120 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst 160 ∗ ptsTo src dIn (proj51Bytes p))
    (fun rets => ⌜rets = []⌝ ∗
      (sepExists fun c : Completed51Point =>
        ⌜Completed51Valid c (edAdd Q Q)⌝ ∗ ptsTo dst .full (completed51Bytes c)) ∗
      ptsTo src dIn (proj51Bytes p))

private def fe51MulV4Spec (dst pA pB : BitVec 64) (dA dB : Dfrac)
    (a b : Fe51) : V4CallSpec SepProp :=
  v4SpecExact 2 [.int .w64 pA, .int .w64 pB, .int .w64 dst]
    (⌜Fe51Wide a ∧ Fe51Wide b ∧
      dst.toNat + 40 ≤ 2 ^ 64 ∧ pA.toNat + 40 ≤ 2 ^ 64 ∧ pB.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst 40 ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b))
    (fun rets => ⌜rets = []⌝ ∗
      (sepExists fun out : Fe51 =>
        ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
        ptsTo dst .full (fe51Bytes out)) ∗
      ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b))

private def mulPow2Ext (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := mulPow2SymAddr pl
  calls := fun sym cc sp =>
    (sym = 0 ∧ cc = 1 ∧ ∃ dst src dIn p Q, sp = projDoubleV4Spec dst src dIn p Q) ∨
    (sym = 1 ∧ cc = 2 ∧ ∃ dst pA pB dA dB a b, sp = fe51MulV4Spec dst pA pB dA dB a b)
  callsInd := fun _ _ _ => False
  callConvs := c25519EdMulPow2_ccTable

private def mulPow2Prog : MidProg :=
  MidProg.add MidProg.empty 2 {
    fn := c25519EdMulPow2_l2, cc := 0
    abPred := FrameChunksAbLayout c25519EdMulPow2_hints.frameSize c25519EdMulPow2_hints.chunks
  }

private abbrev mulPow2Arch (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :=
  progArch arm64V4Arch .erased mulPow2Prog (mulPow2Ext pl) { tlsBase := 0#64 } (fun o _ => onExit o)

private def mulPow2V4Spec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (k : Nat) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    sepExists fun k64 : BitVec 64 =>
      ⌜args = [.int .w64 outPtr, .int .w64 selfPtr, .int .w64 k64] ∧
        k64.truncate 32 = BitVec.ofNat 32 k ∧ 0 < k ∧ k < 2 ^ 32 ∧ Ed51Valid pt P ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)
  post := fun _ _ =>
    (sepExists fun out : Ed51Point =>
      ⌜Ed51Valid out (iterEdDouble k P)⌝ ∗ ptsTo outPtr .full (ed51Bytes out)) ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)

private theorem mulPow2_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded mulPow2Atom pl)
    (hven : ∀ off ∈ mulByPow2CallOffsets, pl.veneerAt mulPow2Atom.id off = none)
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    Arm64ProgLinked onExit ctx mulPow2Prog (mulPow2Ext pl) mulPow2StackOf .sysv := by
  have hExt : Arm64ExtSound onExit ctx (mulPow2Ext pl) mulPow2StackOf .sysv := by
    intro sym ccId cc sig sp hCall hCc hSig
    rcases hCall with ⟨rfl, rfl, dst, src, dIn, p, Q, rfl⟩ | ⟨rfl, rfl, dst, pA, pB, dA, dB, a, b, rfl⟩
    · injection hCc with hccEq; subst hccEq
      exact fnSpecAt_v4SpecExact_of_abiCallOk hSig (Nat.le_refl _) (hdouble dst src dIn p Q)
        (fun rb hargs => by
          simp only [readCallConvArgs, List.map, List.cons.injEq, and_true] at hargs
          dsimp only [projDoubleSpec]; apply AtomSep.pure_sepConj_elim_left; rintro ⟨hp, hd, hs⟩
          exact AtomSep.pure_sepConj_intro_left ⟨by injection hargs.2, by injection hargs.1, hp, hd, hs⟩ (Entails.refl _))
        (fun _ _ => AtomSep.pure_sepConj_intro_left rfl (Entails.refl _))
    · injection hCc with hccEq; subst hccEq
      exact fnSpecAt_v4SpecExact_of_abiCallOk hSig (Nat.le_refl _) (hmul dst pA pB dA dB a b)
        (fun rb hargs => by
          simp only [readCallConvArgs, List.map, List.cons.injEq, and_true] at hargs
          dsimp only [fe51MulSpec]; apply AtomSep.pure_sepConj_elim_left; rintro ⟨ha, hb, hd, hpa, hpb⟩
          exact AtomSep.pure_sepConj_intro_left
            ⟨by injection hargs.2.2, by injection hargs.1, by injection hargs.2.1, ha, hb, hd, hpa, hpb⟩ (Entails.refl _))
        (fun _ _ => AtomSep.pure_sepConj_intro_left rfl (Entails.refl _))
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSymAddr _ _ hCalls' => ?_
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded mulPow2Atom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => hven r.offset (mulPow2_relocs_mem r hr hk))
  refine c25519EdMulPow2_lowerSoundWith onExit pl ctx envCtx 416 (fun d => mulPow2StackOf d.sym)
    hcode hVen (by decide) fun desc calleeCc sig spec hMem hCc hSig hCall => ?_
  rcases List.mem_cons.mp hMem with rfl | hMem
  · exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, projDoubleSym,
      hSymAddr, mulPow2Ext, mulPow2SymAddr] using hCalls' 0 1 calleeCc sig spec hCc hSig hCall⟩
  · rcases List.mem_singleton.mp hMem with rfl
    exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, fe51MulSym,
      hSymAddr, mulPow2Ext, mulPow2SymAddr] using hCalls' 1 2 calleeCc sig spec hCc hSig hCall⟩

private theorem zext64_ofNat32_sub1 (n : Nat) (hpos : 0 < n) (hlt : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n - 1#32) = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]; omega

private theorem trunc32_ofNat64 (n : Nat) (hlt : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hlt]

private theorem bv32_ne_one (n : Nat) (hlt : n + 2 < 2 ^ 32) : BitVec.ofNat 32 (n + 2) ≠ 1#32 :=
  fun he => by have := congrArg BitVec.toNat he; simp at this; omega

private theorem mulPow2_call_double {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {Pre F : SepProp}
    (dst src : BitVec 64) (dIn : Dfrac) (p : Proj51Point) (Q : EdPoint)
    (hArgs : envGetList env argVars = [.int .w64 src, .int .w64 dst])
    (hp : Proj51Valid p Q) (hdst : dst.toNat + 160 ≤ 2 ^ 64) (hsrc : src.toNat + 120 ≤ 2 ^ 64)
    (hPre : Pre ⊢ |==> ((ptsToUninit dst 160 ∗ ptsTo src dIn (proj51Bytes p)) ∗ F))
    (hCont : ∀ c : Completed51Point, Completed51Valid c (edAdd Q Q) →
      (ptsTo dst .full (completed51Bytes c) ∗ ptsTo src dIn (proj51Bytes p) ∗ F) ⊢
      wpOps (mulPow2Arch onExit pl) .erased (mulPow2Ext pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (mulPow2Arch onExit pl) .erased (mulPow2Ext pl) { tlsBase := 0#64 } ab (fun o _ => onExit o)
      (.call 0 1 argVars :: rest) env k := by
  refine arm64WpProgOps_call_ext_bupd (F := F) (spec := projDoubleV4Spec dst src dIn p Q)
    rfl (Or.inl ⟨rfl, rfl, dst, src, dIn, p, Q, rfl⟩) ?_ ?_
  · dsimp only [projDoubleV4Spec, v4SpecExact]; rw [hArgs]
    exact Entails.trans hPre (AtomSep.bupd_mono (sepConj_mono_left _
      (AtomSep.pure_sepConj_intro_left rfl (AtomSep.pure_sepConj_intro_left ⟨hp, hdst, hsrc⟩ (Entails.refl _)))))
  · intro rets; dsimp only [projDoubleV4Spec, v4SpecExact]; simp only [AtomSep.sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; rintro rfl
    rw [AtomSep.sepExists_sepConj_left]; apply AtomSep.sepExists_elim; intro c
    simp only [AtomSep.sepConj_assoc]; apply AtomSep.pure_sepConj_elim_left; intro hc
    exact Entails.trans (by sep_perm) (hCont c hc)

private theorem mulPow2_call_mul {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {Pre F : SepProp}
    (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51)
    (hArgs : envGetList env argVars = [.int .w64 pA, .int .w64 pB, .int .w64 dst])
    (ha : Fe51Wide a) (hb : Fe51Wide b)
    (hdst : dst.toNat + 40 ≤ 2 ^ 64) (hpA : pA.toNat + 40 ≤ 2 ^ 64) (hpB : pB.toNat + 40 ≤ 2 ^ 64)
    (hPre : Pre ⊢ (ptsToUninit dst 40 ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b)) ∗ F)
    (hCont : ∀ out : Fe51, Fe51Tight out → fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b) →
      (ptsTo dst .full (fe51Bytes out) ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b) ∗ F) ⊢
      wpOps (mulPow2Arch onExit pl) .erased (mulPow2Ext pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (mulPow2Arch onExit pl) .erased (mulPow2Ext pl) { tlsBase := 0#64 } ab (fun o _ => onExit o)
      (.call 1 2 argVars :: rest) env k := by
  refine arm64WpProgOps_call_ext (F := F) (spec := fe51MulV4Spec dst pA pB dA dB a b)
    rfl (Or.inr ⟨rfl, rfl, dst, pA, pB, dA, dB, a, b, rfl⟩) ?_ ?_
  · dsimp only [fe51MulV4Spec, v4SpecExact]; rw [hArgs]
    exact Entails.trans hPre (sepConj_mono_left _
      (AtomSep.pure_sepConj_intro_left rfl (AtomSep.pure_sepConj_intro_left ⟨ha, hb, hdst, hpA, hpB⟩ (Entails.refl _))))
  · intro rets; dsimp only [fe51MulV4Spec, v4SpecExact]; simp only [AtomSep.sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; rintro rfl
    rw [AtomSep.sepExists_sepConj_left]; apply AtomSep.sepExists_elim; intro out
    simp only [AtomSep.sepConj_assoc]; apply AtomSep.pure_sepConj_elim_left; rintro ⟨ht, hfp⟩
    exact Entails.trans (by sep_perm) (hCont out ht hfp)

local macro "step_fe51_mul" dst:term "," pA:term "," pB:term "," a:term "," b:term ","
    ha:term "," hb:term "," hdst:term "," hpA:term "," hpB:term " => "
    out:ident ht:ident hfp:ident : tactic =>
  `(tactic| (
    prog_steps_block
    refine mulPow2_call_mul $dst $pA $pB .full .full $a $b
      (by simp [envGetList, envGet]) $ha $hb $hdst $hpA $hpB
      (by sep_cancel; exact Entails.refl _) fun $out $ht $hfp => ?_))

private def mulPow2Bufs (ab : AllocaId → BitVec 64) (outPtr selfPtr : BitVec 64)
    (dqSelf : Dfrac) (pt : Ed51Point) (acc : Proj51Point) : SepProp :=
  ptsToUninit (ab 0) 160 ∗ ptsTo (ab 0 + 160#64) .full (proj51Bytes acc) ∗
  ptsToUninit (ab 0 + 280#64) 8 ∗ ptsToUninit (ab 0 + 288#64) 160 ∗
  ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)

private def mulPow2BlockCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (k : Nat) : MidBlockCtx arm64V4Arch .erased where
  prog := mulPow2Prog; ext := mulPow2Ext pl; cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o; fn := c25519EdMulPow2_l2; ab := ab
  post := fun rets => |==> (midAllocaRes arm64V4Arch.logic c25519EdMulPow2_l2.allocas ab ∗
    (mulPow2V4Spec outPtr selfPtr dqSelf pt P k).post [] rets)

private theorem mulPow2_b3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (k : Nat) (acc : Proj51Point) (Q : EdPoint)
    (hQeq : edAdd Q Q = iterEdDouble k P) (hab : (ab 0).toNat + 448 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64) (hacc : Proj51Valid acc Q) :
    (|==> mulPow2Bufs ab outPtr selfPtr dqSelf pt acc) ⊢
    (mulPow2BlockCtx onExit pl ab outPtr selfPtr dqSelf pt P k).wpBlk 3
      [.int .w64 outPtr, .int .w64 (ab 0 + 448#64)] := by
  dsimp only [mulPow2BlockCtx, mulPow2Bufs]
  prog_enter; prog_steps_block
  refine mulPow2_call_double (ab 0 + 288#64) (ab 0 + 160#64) .full acc Q
    (by simp [envGetList, envGet]) hacc
    (slot_bnd_of_le hab (off := 288) (sz := 160)) (slot_bnd_of_le hab (off := 160) (sz := 120))
    (AtomSep.bupd_mono (by sep_cancel; exact Entails.refl _)) fun c hc => ?_
  rw [ptsTo_completed51_fields (ab 0 + 288#64) .full c]
  prog_alloca_split outPtr into [40, 40, 40, 40]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  step_fe51_mul outPtr, (ab 0 + 288#64), (ab 0 + 408#64), c.X, c.T, hc.1.1, hc.1.2.2.2,
    (by simpa using slot_bnd_of_le hout_bnd (off := 0) (sz := 40)),
    (slot_bnd_of_le hab (off := 288) (sz := 40)), (slot_bnd_of_le hab (off := 408) (sz := 40)) => xOut hxOut_t hxOut_fp
  step_fe51_mul (outPtr + 40#64), (ab 0 + 328#64), (ab 0 + 368#64), c.Y, c.Z, hc.1.2.1, hc.1.2.2.1,
    (slot_bnd_of_le hout_bnd (off := 40) (sz := 40)),
    (slot_bnd_of_le hab (off := 328) (sz := 40)), (slot_bnd_of_le hab (off := 368) (sz := 40)) => yOut hyOut_t hyOut_fp
  step_fe51_mul (outPtr + 80#64), (ab 0 + 368#64), (ab 0 + 408#64), c.Z, c.T, hc.1.2.2.1, hc.1.2.2.2,
    (slot_bnd_of_le hout_bnd (off := 80) (sz := 40)),
    (slot_bnd_of_le hab (off := 368) (sz := 40)), (slot_bnd_of_le hab (off := 408) (sz := 40)) => zOut hzOut_t hzOut_fp
  step_fe51_mul (outPtr + 120#64), (ab 0 + 288#64), (ab 0 + 328#64), c.X, c.Y, hc.1.1, hc.1.2.1,
    (slot_bnd_of_le hout_bnd (off := 120) (sz := 40)),
    (slot_bnd_of_le hab (off := 288) (sz := 40)), (slot_bnd_of_le hab (off := 328) (sz := 40)) => tOut htOut_t htOut_fp
  have hout_val : Ed51Valid ⟨xOut, yOut, zOut, tOut⟩ (iterEdDouble k P) :=
    hQeq ▸ completed51_as_ed51_valid hc hxOut_t hxOut_fp hyOut_t hyOut_fp hzOut_t hzOut_fp htOut_t htOut_fp
  prog_steps_block
  refine Entails.trans (by
      have hc_fold := (ptsTo_completed51_fields (ab 0 + 288#64) .full c).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hc_fold; rw [← hc_fold]; sep_perm : _ ⊢
      (ptsTo (ab 0 + 160#64) .full (proj51Bytes acc) ∗ ptsTo (ab 0 + 288#64) .full (completed51Bytes c)) ∗
      (ptsToUninit (ab 0) 160 ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
       ptsTo outPtr .full (fe51Bytes xOut) ∗ ptsTo (outPtr + 40#64) .full (fe51Bytes yOut) ∗
       ptsTo (outPtr + 80#64) .full (fe51Bytes zOut) ∗ ptsTo (outPtr + 120#64) .full (fe51Bytes tOut) ∗
       ptsTo selfPtr dqSelf (ed51Bytes pt))) ?_
  refine Entails.trans (sepConj_mono_left _ (AtomSep.bupd_sep_pair
      (bupd_uninit (ab 0 + 160#64) (proj51Bytes acc) 120 (by simp [proj51Bytes]))
      (bupd_uninit (ab 0 + 288#64) (completed51Bytes c) 160 (by simp [completed51Bytes])))) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  dsimp only [mulPow2V4Spec]
  simp only [midAllocaRes_arm64_eq, allocaRes, c25519EdMulPow2_l2,
    ProofLib.V4.L2.raiseFn, GeneratedLean.VDec.C25519V5EdMulPow2Decomp.c25519EdMulPow2_l1]
  have hAllocJoin : ptsToUninit (ab 0) 448 =
      (ptsToUninit (ab 0) 160 ∗ ptsToUninit (ab 0 + 160#64) 120 ∗
       ptsToUninit (ab 0 + 280#64) 8 ∗ ptsToUninit (ab 0 + 288#64) 160) := by
    have u := @AtomSep.ptsToUninit_add (ab 0)
    rw [u (by decide : 288 + 160 ≤ _), u (by decide : 280 + 8 ≤ _), u (by decide : 160 + 120 ≤ _)]
    simp only [AtomSep.sepConj_assoc]
  refine Entails.trans ?_ (sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hab (Entails.refl _)))
  refine Entails.trans ?_ (AtomSep.sepConj_mono_right _
    (sepConj_mono_left _ (AtomSep.sepExists_intro _ (⟨xOut, yOut, zOut, tOut⟩ : Ed51Point))))
  refine Entails.trans ?_ (AtomSep.sepConj_mono_right _
    (sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hout_val (Entails.refl _))))
  rw [ptsTo_ed51_fields outPtr .full ⟨xOut, yOut, zOut, tOut⟩, hAllocJoin]
  sep_cancel; exact Entails.refl _

private def mulPow2LoopInv (ab : AllocaId → BitVec 64) (outPtr selfPtr : BitVec 64)
    (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint) (k n : Nat) (args : List Val) : SepProp :=
  sepExists fun acc : Proj51Point => sepExists fun Q : EdPoint =>
    ⌜args = [.int .w64 outPtr, .int .w64 (ab 0 + 448#64), .int .w64 (BitVec.ofNat 64 n),
              .int .w64 (ab 0), .int .w64 (ab 0 + 288#64)] ∧
      0 < n ∧ n < 2 ^ 32 ∧ Proj51Valid acc Q ∧ iterEdDouble (n + 1) Q = iterEdDouble k P⌝ ∗
    |==> mulPow2Bufs ab outPtr selfPtr dqSelf pt acc

set_option maxHeartbeats 400000 in
private theorem mulPow2_b2_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (k : Nat)
    (hab : (ab 0).toNat + 448 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64) :
    ∀ (n : Nat) (args : List Val),
      mulPow2LoopInv ab outPtr selfPtr dqSelf pt P k n args ⊢
      (mulPow2BlockCtx onExit pl ab outPtr selfPtr dqSelf pt P k).wpBlk 2 args := by
  dsimp only [MidBlockCtx.wpBlk, mulPow2BlockCtx]
  refine wpBlockTerm_loop_gen (A := mulPow2Arch onExit pl) 2 (mulPow2LoopInv ab outPtr selfPtr dqSelf pt P k) ?_
  intro n args ih
  dsimp only [mulPow2LoopInv, mulPow2Bufs]
  apply AtomSep.sepExists_elim; intro acc; apply AtomSep.sepExists_elim; intro Q
  apply AtomSep.pure_sepConj_elim_left; rintro ⟨rfl, hn_pos, hn_lt, hacc, hQeq⟩
  rcases n with _ | m'
  · omega
  prog_enter; prog_steps_block
  refine mulPow2_call_double (ab 0) (ab 0 + 160#64) .full acc Q
    (by simp [envGetList, envGet]) hacc
    (by simpa using slot_bnd_of_le hab (off := 0) (sz := 160)) (slot_bnd_of_le hab (off := 160) (sz := 120))
    (AtomSep.bupd_mono (by sep_cancel; exact Entails.refl _)) fun c hc => ?_
  rw [ptsTo_completed51_fields (ab 0) .full c]
  prog_alloca_split (ab 0 + 288#64) into [40, 40, 40, 40]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  step_fe51_mul (ab 0 + 288#64), (ab 0), (ab 0 + 120#64), c.X, c.T, hc.1.1, hc.1.2.2.2,
    (slot_bnd_of_le hab (off := 288) (sz := 40)),
    (by simpa using slot_bnd_of_le hab (off := 0) (sz := 40)),
    (slot_bnd_of_le hab (off := 120) (sz := 40)) => x1 hx1_t hx1_fp
  step_fe51_mul (ab 0 + 328#64), (ab 0 + 40#64), (ab 0 + 80#64), c.Y, c.Z, hc.1.2.1, hc.1.2.2.1,
    (slot_bnd_of_le hab (off := 328) (sz := 40)),
    (slot_bnd_of_le hab (off := 40) (sz := 40)), (slot_bnd_of_le hab (off := 80) (sz := 40)) => y1 hy1_t hy1_fp
  step_fe51_mul (ab 0 + 368#64), (ab 0 + 80#64), (ab 0 + 120#64), c.Z, c.T, hc.1.2.2.1, hc.1.2.2.2,
    (slot_bnd_of_le hab (off := 368) (sz := 40)),
    (slot_bnd_of_le hab (off := 80) (sz := 40)), (slot_bnd_of_le hab (off := 120) (sz := 40)) => z1 hz1_t hz1_fp
  have hnext_val : Proj51Valid ⟨x1, y1, z1⟩ (edAdd Q Q) :=
    completed51_as_proj51_valid hc hx1_t hx1_fp hy1_t hy1_fp hz1_t hz1_fp
  generalize hnext : (⟨x1, y1, z1⟩ : Proj51Point) = nextAcc at hnext_val
  refine Entails.trans (by
      rw [← hnext, ptsTo_proj51_fields (ab 0 + 288#64) .full ⟨x1, y1, z1⟩, ptsTo_completed51_fields (ab 0) .full c]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm : _ ⊢
      ptsTo (ab 0 + 288#64) .full (proj51Bytes nextAcc) ∗ ptsTo (ab 0 + 160#64) .full (proj51Bytes acc) ∗
      ptsTo (ab 0) .full (completed51Bytes c) ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
      ptsToUninit (ab 0 + 408#64) 40 ∗ ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)) ?_
  conv =>
    arg 1
    rw [proj51Bytes_ptsTo16_eq (ab 0 + 288#64) .full nextAcc, proj51Bytes_ptsTo16_eq (ab 0 + 160#64) .full acc]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
  prog_steps_block 12; prog_steps_block 12; prog_steps_block 12
  simp only [Val.encodeLE, trunc32_ofNat64 (m' + 1) hn_lt, zext64_ofNat32_sub1 (m' + 1) hn_pos hn_lt]
  refine Entails.trans (?_ : _ ⊢ |==> mulPow2Bufs ab outPtr selfPtr dqSelf pt nextAcc) ?_
  · have h160_j := proj51Bytes_ptsTo16_eq (ab 0 + 160#64) .full nextAcc
    have h288_j := proj51Bytes_ptsTo16_eq (ab 0 + 288#64) .full nextAcc
    have h288_u : ptsToUninit (ab 0 + 288#64) 160 =
        (ptsToUninit (ab 0 + 288#64) 120 ∗ ptsToUninit (ab 0 + 408#64) 40) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using @AtomSep.ptsToUninit_add (ab 0 + 288#64) 120 40 (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.ptsToU64] at h160_j h288_j
    refine Entails.trans (by rw [h160_j, h288_j]; sep_perm : _ ⊢
      (ptsTo (ab 0) .full (completed51Bytes c) ∗ ptsTo (ab 0 + 288#64) .full (proj51Bytes nextAcc)) ∗
      (ptsTo (ab 0 + 160#64) .full (proj51Bytes nextAcc) ∗ ptsToUninit (ab 0 + 280#64) 8 ∗
       ptsToUninit (ab 0 + 408#64) 40 ∗ ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt))) ?_
    refine Entails.trans (sepConj_mono_left _ (AtomSep.bupd_sep_pair
        (bupd_uninit (ab 0) (completed51Bytes c) 160 (by simp [completed51Bytes]))
        (bupd_uninit (ab 0 + 288#64) (proj51Bytes nextAcc) 120 (by simp [proj51Bytes])))) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    dsimp only [mulPow2Bufs]; rw [h288_u]; sep_perm
  · cases m' with
    | zero =>
      simp only [show (BitVec.ofNat 32 (0 + 1) != 1#32) = false by decide, Bool.false_eq_true, ↓reduceIte]
      exact mulPow2_b3_ok ab outPtr selfPtr dqSelf pt P k nextAcc (edAdd Q Q) hQeq hab hout_bnd hnext_val
    | succ m'' =>
      simp only [show (BitVec.ofNat 32 (m'' + 1 + 1) != 1#32) = true from
          bne_iff_ne.mpr (bv32_ne_one m'' (by omega)), ↓reduceIte]
      refine Entails.trans ?_ (ih (m'' + 1) _ (by omega))
      dsimp only [mulPow2LoopInv]
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ nextAcc)
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ (edAdd Q Q))
      exact AtomSep.pure_sepConj_intro_left ⟨by simp, by omega, by omega, hnext_val, hQeq⟩ (Entails.refl _)

/-- `AbiCallOk` contract for `EdwardsPoint::mul_by_pow_2`. -/
theorem edwards_mul_by_pow_2_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint) (k : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl)
    (hven : ∀ off ∈ mulByPow2CallOffsets,
      pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id off = none := by
      decide)
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id)
      ctx (edwardsMulByPow2Spec outPtr selfPtr dqSelf pt P k) := by
  have hlinked := mulPow2_linked hcode hven hdouble hmul
  refine AbiCallOk.conseq
    (spec := V4CallSpec.toAbiSpec c25519EdMulPow2_cc 928 (mulPow2V4Spec outPtr selfPtr dqSelf pt P k))
    (Nat.le_refl _) ?_ (fun _ _ => Entails.refl _)
    (abiCallOk_of_wpProgCall_noTpidr hlinked (tp := 0#64) (ccId := 0) (cc := c25519EdMulPow2_cc)
      (sym := 2) (spec := mulPow2V4Spec outPtr selfPtr dqSelf pt P k) rfl rfl ?_)
  · intro rb
    dsimp only [edwardsMulByPow2Spec, V4CallSpec.toAbiSpec, mulPow2V4Spec]
    apply AtomSep.pure_sepConj_elim_left
    rintro ⟨hx8, hx0, hx1, hk_pos, hk_lt, hpt_val, hout_bnd, hself_bnd⟩
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb.x1)
    apply AtomSep.pure_sepConj_intro_left
    · refine ⟨?_, hx1, hk_pos, hk_lt, hpt_val, hout_bnd, hself_bnd⟩
      change [Val.int W.w64 rb.x8, Val.int W.w64 rb.x0, Val.int W.w64 rb.x1] = _
      rw [hx8, hx0]
    · exact Entails.refl _
  · intro args
    dsimp only [mulPow2V4Spec]
    apply AtomSep.sepExists_elim; intro k64
    apply AtomSep.pure_sepConj_elim_left
    rintro ⟨rfl, hk64, hk_pos, hk_lt, hpt_val, hout_bnd, hself_bnd⟩
    prog_inline; intro ab _habPred
    prog_alloca_split (ab 0) into [160, 16, 16, 8, 16, 16, 8, 16, 16, 8, 8, 160]
    rw [AtomSep.sepConj_comm (ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt))]
    simp only [AtomSep.sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; intro hab
    change (ab 0).toNat + 448 ≤ 2 ^ 64 at hab
    conv =>
      arg 1
      rw [ptsTo_ed51_fields selfPtr dqSelf pt,
          fe51Bytes_ptsTo16_eq selfPtr dqSelf pt.X,
          fe51Bytes_ptsTo16_eq (selfPtr + 40#64) dqSelf pt.Y,
          fe51Bytes_ptsTo16_eq (selfPtr + 80#64) dqSelf pt.Z]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
    prog_enter; prog_steps_block 12; prog_steps_block 12; prog_steps_block 12
    simp only [Val.encodeLE, hk64, zext64_ofNat32_sub1 k hk_pos hk_lt]
    let acc0 : Proj51Point := ⟨pt.X, pt.Y, pt.Z⟩
    have hacc0 : Proj51Valid acc0 P := ed51Valid_to_proj51Valid hpt_val
    refine Entails.trans (by
        have ha0 := ptsTo_ed51_fields selfPtr dqSelf pt
        rw [fe51Bytes_ptsTo16_eq selfPtr, fe51Bytes_ptsTo16_eq (selfPtr + 40#64),
            fe51Bytes_ptsTo16_eq (selfPtr + 80#64)] at ha0
        have hacc0_j := ptsTo_proj51_fields (ab 0 + 160#64) .full acc0
        rw [fe51Bytes_ptsTo16_eq (ab 0 + 160#64), fe51Bytes_ptsTo16_eq (ab 0 + 160#64 + 40#64),
            fe51Bytes_ptsTo16_eq (ab 0 + 160#64 + 80#64)] at hacc0_j
        simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.ptsToU64] at ha0 hacc0_j
        dsimp only [mulPow2Bufs]; rw [ha0, hacc0_j]; sep_cancel : _ ⊢ mulPow2Bufs ab outPtr selfPtr dqSelf pt acc0) ?_
    rcases k with _ | k'
    · omega
    · cases k' with
      | zero =>
        refine wpTerm_condBr_erased_eq (A := mulPow2Arch onExit pl) (cond := true) (inst := inferInstance)
          (by simp [envGet, Val.asBool]) rfl rfl rfl rfl ?_
        simp only [↓reduceIte]
        exact Entails.trans (AtomSep.bupd_intro _)
          (mulPow2_b3_ok ab outPtr selfPtr dqSelf pt P 1 acc0 P rfl hab hout_bnd hacc0)
      | succ k'' =>
        refine wpTerm_condBr_erased_eq (A := mulPow2Arch onExit pl) (cond := false) (inst := inferInstance)
          (by simp [envGet, Val.asBool, beq_eq_false_iff_ne.mpr (bv32_ne_one k'' (by omega))]) rfl rfl rfl rfl ?_
        simp only [Bool.false_eq_true, ↓reduceIte, envGetList]
        prog_steps_block
        refine Entails.trans ?_
          (mulPow2_b2_loop_ok ab outPtr selfPtr dqSelf pt P (k'' + 1 + 1) hab hout_bnd (k'' + 1) _)
        dsimp only [mulPow2LoopInv]
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ acc0)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ P)
        exact AtomSep.pure_sepConj_intro_left ⟨by simp [evalCorePureOp, evalBinOp, Val.asInt]; bv_solve, by omega, by omega, hacc0, rfl⟩ (AtomSep.bupd_intro _)

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2
