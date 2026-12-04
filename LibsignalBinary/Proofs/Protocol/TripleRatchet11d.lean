/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet10a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Protocol.TripleRatchet6

/-!
# `TripleRatchet::from_session_state` Framed Steps `+0x108 .. +0x23c` (`Protocol.TripleRatchet11d`, `P117`)

Proves the three `<= 28`-instruction framed steps (`tr_step_108_to_16c`, `tr_step_16c_to_1dc`,
`tr_step_1dc_to_23c`) and `OptSenderChainAt` byte-packing lemmas (`pack_sc_none`, `pack_sc_some`)
for `P117` (`TripleRatchet::from_session_state`, `0x268954`, `hpl.sym_38`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet11d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (MachineRegs SepProp SepPersistent Entails Reaches regsOwn ptsTo ptsToU32 ptsToU64
  ptsToUninit ptsToUninit_add ptsTo_append sepExists_intro sepConj_assoc emp_sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (PublicKey SenderChain)
open VerifiedLibraries.Common (clampScalarBytes)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt PrivateKeyAt KeyPairAt ChainKeyAt
  OptSenderChainAt)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_mat_uninit
  reaches_forget_ptsTo ofNat64_add_one_ne_zero SimdCsEq simdCsEq_v8_15)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (zext64_trunc8 trunc32_zext64 trunc16_zext64
  le16_w16 le32_w32 le64_w64)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (keyToBytes32_bytesToKey32)
open LibsignalBinary.Proofs.Protocol.TripleRatchet6 (join_pts)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (trMaxForwardJumps)

/-! ## 1. Pure Helpers & `OptSenderChainAt` Byte-Packing -/

private theorem list_len7_expand {bs : List (BitVec 8)} (h : bs.length = 7) :
    ∃ b0 b1 b2 b3 b4 b5 b6, bs = [b0, b1, b2, b3, b4, b5, b6] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  exact ⟨b0, b1, b2, b3, b4, b5, b6, rfl⟩

private theorem compl_zero64 : ~~~(0#64 : BitVec 64) = 0xffffffffffffffff#64 := by decide

set_option maxRecDepth 8192 in
private theorem bound_tr_1d8 : 0x1d8 + 4 ≤ trFromSessionStateAtom.bytes.length := by decide

set_option maxRecDepth 8192 in
private theorem noreloc_tr_1d8 :
    Carbon.ObjLink.relocSiteAt trFromSessionStateAtom.relocs 0x1d8 = none := by decide

set_option maxRecDepth 8192 in
private theorem decode_tr_1d8 :
    Arm64.decode (word32OfBytesLE trFromSessionStateAtom.bytes 0x1d8) =
      some (.condSelect .W64 .CSINV (.gpr 8#5) (.gpr 10#5) .xzr .EQ) := by decide

private theorem eval_csinv_1d8 (pc : BitVec 64) (r : MachineRegs)
    (w1 : BitVec 32) (selfSession : Bool)
    (hself : (w1 != 0#32) = selfSession)
    (hp : r.pstate = Carbon.subPState w1 0#32)
    (hx10 : r.x10 = BitVec.zeroExtend 64 (BitVec.truncate 32 25000#64)) :
    Carbon.evalPureInstr? pc (.condSelect .W64 .CSINV (.gpr 8#5) (.gpr 10#5) .xzr .EQ) r =
      some (pc + 4#64, { r with x8 := BitVec.ofNat 64 (trMaxForwardJumps selfSession) }) := by
  have hcond : ConditionHolds .EQ r.pstate = (w1 == 0#32) := by
    rw [hp, Carbon.conditionHolds_EQ_subPState]
  dsimp only [Carbon.evalPureInstr?, Carbon.evalCondSelectPure]
  rw [hcond]
  cases selfSession with
  | false =>
    have heq : (w1 == 0#32) = true := by
      rw [bne_eq_false_iff_eq] at hself; exact beq_iff_eq.mpr hself
    have hx10' : r.x10 = BitVec.ofNat 64 (trMaxForwardJumps false) := by
      rw [hx10]; decide
    rw [heq]
    simp +zetaHave only [↓reduceIte,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    conv => lhs; rw [hx10']
    simp only [MachineRegs.writeGpr, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  | true =>
    have hne : (w1 == 0#32) = false := by
      rw [bne_iff_ne] at hself; exact beq_eq_false_iff_ne.mpr hself
    have hmax : (0xffffffffffffffff#64 : BitVec 64) = BitVec.ofNat 64 (trMaxForwardJumps true) := by
      decide
    rw [hne]
    simp +zetaHave only [Bool.false_eq_true, ↓reduceIte,
      MachineRegs.readReg, MachineRegs.readReg64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      compl_zero64, hmax]

/-- Assembled `104`-byte `scBytes104` written at `sp + 0x40 .. +0xa8` by `tr_step_108..23c`. -/
@[expose] def assembledSc104 (x2 x3 x4 : BitVec 64) (x17 : BitVec 64) (w8_60 : BitVec 32)
    (b18 : BitVec 8) (s130 s134 : List (BitVec 8)) (x9 : BitVec 64) (q0 : BitVec 128)
    (b12 : BitVec 8) (w15 : BitVec 32) (x16 : BitVec 64) (w14 : BitVec 32)
    (x11 : BitVec 64) (w13 : BitVec 32) (s120 : List (BitVec 8)) (b128 : BitVec 8)
    (w10 : BitVec 32) : List (BitVec 8) :=
  leBytes64 x2 ++ leBytes64 x3 ++ leBytes64 x4 ++ leBytes64 x17 ++ leBytes32 w8_60 ++
    [b18] ++ s130 ++ s134 ++ leBytes64 x9 ++ leBytes128 q0 ++ [b12] ++
    leBytes32 w15 ++ leBytes64 x16 ++ leBytes16 (w14.truncate 16) ++
    [BitVec.truncate 8 (w14 >>> 16)] ++ leBytes32 (x11.truncate 32) ++
    [BitVec.truncate 8 (x11 >>> 32)] ++ leBytes16 (w13.truncate 16) ++
    [BitVec.truncate 8 (w13 >>> 16)] ++ s120 ++ [b128] ++ leBytes32 w10

theorem assembledSc104_length (x2 x3 x4 x17 : BitVec 64) (w8_60 : BitVec 32)
    (b18 : BitVec 8) {s130 s134 : List (BitVec 8)} (x9 : BitVec 64) (q0 : BitVec 128)
    (b12 : BitVec 8) (w15 : BitVec 32) (x16 : BitVec 64) (w14 : BitVec 32)
    (x11 : BitVec 64) (w13 : BitVec 32) {s120 : List (BitVec 8)} (b128 : BitVec 8)
    (w10 : BitVec 32)
    (hs130 : s130.length = 4) (hs134 : s134.length = 2) (hs120 : s120.length = 8) :
    (assembledSc104 x2 x3 x4 x17 w8_60 b18 s130 s134 x9 q0 b12 w15 x16 w14 x11 w13 s120 b128 w10).length =
      104 := by
  have l128 : ∀ w : BitVec 128, (leBytes128 w).length = 16 := fun _ => rfl
  have l64 : ∀ w : BitVec 64, (leBytes64 w).length = 8 := fun _ => rfl
  have l32 : ∀ w : BitVec 32, (leBytes32 w).length = 4 := fun _ => rfl
  have l16 : ∀ w : BitVec 16, (leBytes16 w).length = 2 := fun _ => rfl
  dsimp only [assembledSc104]
  simp only [List.length_append, List.length_cons, List.length_nil,
    l128, l64, l32, l16, hs130, hs134, hs120]

theorem pack_sc_none (ptr : BitVec 64) (x3 x4 x17 : BitVec 64) (w8_60 : BitVec 32)
    (b18 : BitVec 8) {s130 s134 : List (BitVec 8)} (x9 : BitVec 64) (q0 : BitVec 128)
    (b12 : BitVec 8) (w15 : BitVec 32) (x16 : BitVec 64) (w14 : BitVec 32)
    (x11 : BitVec 64) (w13 : BitVec 32) {s120 : List (BitVec 8)} (b128 : BitVec 8)
    (w10 : BitVec 32)
    (hptr104 : ptr.toNat + 104 ≤ 2 ^ 64)
    (hs130 : s130.length = 4) (hs134 : s134.length = 2) (hs120 : s120.length = 8) :
    ptsTo ptr .full
      (assembledSc104 0#64 x3 x4 x17 w8_60 b18 s130 s134 x9 q0 b12 w15 x16 w14 x11 w13 s120 b128 w10) ⊢
      OptSenderChainAt ptr .full none := by
  have l128 : ∀ w : BitVec 128, (leBytes128 w).length = 16 := fun _ => rfl
  have l64 : ∀ w : BitVec 64, (leBytes64 w).length = 8 := fun _ => rfl
  have l32 : ∀ w : BitVec 32, (leBytes32 w).length = 4 := fun _ => rfl
  have l16 : ∀ w : BitVec 16, (leBytes16 w).length = 2 := fun _ => rfl
  let tail100 := [0#8, 0#8, 0#8, 0#8] ++
    (leBytes64 x3 ++ leBytes64 x4 ++ leBytes64 x17 ++ leBytes32 w8_60 ++
      [b18] ++ s130 ++ s134 ++ leBytes64 x9 ++ leBytes128 q0 ++ [b12] ++
      leBytes32 w15 ++ leBytes64 x16 ++ leBytes16 (w14.truncate 16) ++
      [BitVec.truncate 8 (w14 >>> 16)] ++ leBytes32 (x11.truncate 32) ++
      [BitVec.truncate 8 (x11 >>> 32)] ++ leBytes16 (w13.truncate 16) ++
      [BitVec.truncate 8 (w13 >>> 16)] ++ s120 ++ [b128] ++ leBytes32 w10)
  have htail100 : tail100.length = 100 := by
    dsimp only [tail100]
    simp only [List.length_append, List.length_cons, List.length_nil,
      l128, l64, l32, l16, hs130, hs134, hs120]
  have heq : assembledSc104 0#64 x3 x4 x17 w8_60 b18 s130 s134 x9 q0 b12 w15 x16 w14 x11 w13 s120 b128 w10 =
      leBytes32 0#32 ++ tail100 := by
    have h0 : leBytes64 0#64 = leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] := by decide
    dsimp only [assembledSc104, tail100]
    rw [h0]
    simp only [List.append_assoc]
  rw [heq, ptsTo_append (by rw [l32, htail100]; decide), l32]
  dsimp only [OptSenderChainAt, ptsToU32]
  refine Entails.trans ?_ (sepExists_intro _ tail100)
  rw [pure_eq_emp ⟨hptr104, htail100⟩, emp_sepConj]
  sep_frame

theorem pack_sc_some (ptr : BitVec 64) (srPk : PublicKey)
    (skBytes ckBytes : List (BitVec 8)) (ckIdx : BitVec 32)
    (hptr104 : ptr.toNat + 104 ≤ 2 ^ 64)
    (hsk32 : skBytes.length = 32) (hck32 : ckBytes.length = 32) :
    let sc : SenderChain :=
      ⟨⟨srPk, ⟨⟨clampScalarBytes skBytes, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
       ⟨bytesToKey32 ckBytes, ckIdx⟩⟩
    ptsTo ptr .full
      (leBytes32 1#32 ++ srPk.bytes.toList ++ clampScalarBytes skBytes ++ ckBytes ++ leBytes32 ckIdx) ⊢
      OptSenderChainAt ptr .full (some sc) := by
  intro sc
  have l32 : ∀ w : BitVec 32, (leBytes32 w).length = 4 := fun _ => rfl
  have hsr32 : srPk.bytes.toList.length = 32 := srPk.bytes.toList_length
  have hcl32 : (clampScalarBytes skBytes).length = 32 := by simp [clampScalarBytes, hsk32]
  simp only [List.append_assoc]
  rw [ptsTo_append (addr := ptr) (bs1 := leBytes32 1#32)
        (by simp only [List.length_append, l32, hsr32, hcl32, hck32]; decide),
      l32,
      ptsTo_append (addr := ptr + 4#64) (bs1 := srPk.bytes.toList)
        (by simp only [List.length_append, l32, hsr32, hcl32, hck32]; decide),
      hsr32,
      ptsTo_append (addr := (ptr + 4#64) + 32#64) (bs1 := clampScalarBytes skBytes)
        (by simp only [List.length_append, l32, hcl32, hck32]; decide),
      hcl32,
      ptsTo_append (addr := ((ptr + 4#64) + 32#64) + 32#64) (bs1 := ckBytes)
        (by simp only [l32, hck32]; decide),
      hck32]
  dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt, ptsToU32, sc]
  rw [keyToBytes32_bytesToKey32 hck32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [pure_eq_emp hptr104, emp_sepConj,
      pure_eq_emp (by bv_omega : (ptr + 4#64).toNat + 64 ≤ 2 ^ 64), emp_sepConj,
      pure_eq_emp (by bv_omega : (ptr + 4#64).toNat + 32 ≤ 2 ^ 64), emp_sepConj,
      pure_eq_emp (by bv_omega : (ptr + 36#64).toNat + 32 ≤ 2 ^ 64), emp_sepConj,
      pure_eq_emp (by bv_omega : (ptr + 68#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj]
  simp only [BitVec.ofNat, OfNat.ofNat]
  sep_frame

/-! ## 2. Three Framed `<= 28`-Insn Steps for `+0x108 .. +0x23c` -/

set_option maxHeartbeats 240000 in
theorem tr_step_108_to_16c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp statePtr rcBuf : BitVec 64) (rcCap rcLen : Nat) (prev : BitVec 32)
    (rk0 rk1 rk2 rk3 rk4 rk5 rk6 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31 : BitVec 8)
    (s130 s134 : List (BitVec 8)) (dead : SepProp)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hrc63 : rcCap < 2 ^ 63)
    (hs130 : s130.length = 4) (hs134 : s134.length = 2)
    (hsp_al : sp.toNat % 16 = 0)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64)
    (e_20 : rb.x20 = sp + 0x28#64) (e_0 : rb.x0 = statePtr)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r16c : MachineRegs,
      r16c.sp = sp → r16c.x29 = sp + 0x190#64 →
      r16c.x0 = statePtr → r16c.x2 = rb.x2 → r16c.x3 = rb.x3 → r16c.x4 = rb.x4 →
      r16c.x5 = BitVec.zeroExtend 64 prev →
      r16c.x6 = BitVec.ofNat 64 rcCap →
      r16c.x7 = BitVec.zeroExtend 64 (word32OfBytesLE s130 0) →
      r16c.x9 = rb.x9 → r16c.x10 = rb.x10 → r16c.x11 = rb.x11 → r16c.x12 = rb.x12 →
      r16c.x13 = rb.x13 → r16c.x14 = rb.x14 → r16c.x15 = rb.x15 → r16c.x16 = rb.x16 →
      r16c.x17 = rb.x17 → r16c.x18 = rb.x18 →
      r16c.x19 = rb.x19 → r16c.x20 = sp + 0x28#64 → r16c.x21 = rb.x21 → r16c.x22 = rb.x22 →
      r16c.x23 = rb.x23 → r16c.x24 = rcBuf → r16c.x25 = BitVec.ofNat 64 rcLen →
      r16c.x26 = BitVec.zeroExtend 64 (word16OfBytesLE s134 0) →
      r16c.simd.v0 = rb.simd.v0 →
      r16c.pstate = Carbon.subPState (rb.x1.truncate 32) 0#32 →
      SimdCsEq rb0 r16c →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x16c#64)
        (ctx ∗ regsOwn r16c ∗
          ptsTo (sp + 0x60#64) .full (leBytes32 (rb.x8.truncate 32)) ∗
          ptsTo (sp + 0xa8#64) .full [rk0, rk1, rk2, rk3, rk4, rk5, rk6] ∗
          ptsToUninit (sp + 0xf0#64) 4 ∗
          ptsToUninit (sp + 0xf4#64) 2 ∗
          ptsToUninit (sp + 0xf6#64) 2 ∗
          ptsTo (sp + 0xf8#64) .full [rk31] ∗
          ptsTo (sp + 0x100#64) .full [rk0, rk1, rk2, rk3, rk4, rk5, rk6] ∗
          ptsTo (sp + 0x108#64) .full [rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30] ∗
          ptsTo (sp + 0x110#64) .full [rk31] ∗
          ptsTo (sp + 0x118#64) .full [rk0, rk1, rk2, rk3, rk4, rk5, rk6] ∗
          ptsTo (sp + 0x130#64) .full s130 ∗
          ptsTo (sp + 0x134#64) .full s134 ∗
          ptsTo (sp + 0x150#64) .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf) ∗
          ptsTo (sp + 0x160#64) .full (leBytes64 (BitVec.ofNat 64 rcLen)) ∗
          ptsToU32 (statePtr + 0x14c#64) .full prev ∗ dead) post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x108#64)
      (ctx ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x60#64) 4 ∗
        ptsToUninit (sp + 0xa8#64) 7 ∗
        ptsToUninit (sp + 0xf0#64) 8 ∗
        ptsToUninit (sp + 0xf8#64) 1 ∗
        ptsToUninit (sp + 0x100#64) 7 ∗
        ptsTo (sp + 0x108#64) .full [rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30] ∗
        ptsTo (sp + 0x110#64) .full [rk31] ∗
        ptsTo (sp + 0x118#64) .full [rk0, rk1, rk2, rk3, rk4, rk5, rk6] ∗
        ptsTo (sp + 0x130#64) .full s130 ∗
        ptsTo (sp + 0x134#64) .full s134 ∗
        ptsTo (sp + 0x150#64) .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf) ∗
        ptsTo (sp + 0x160#64) .full (leBytes64 (BitVec.ofNat 64 rcLen)) ∗
        ptsToU32 (statePtr + 0x14c#64) .full prev ∗ dead) post := by
  have hr : rb = { rb with sp := sp, x29 := sp + 0x190#64, x20 := sp + 0x28#64, x0 := statePtr } := by
    cases rb; dsimp only at e_sp e_29 e_20 e_0 ⊢; rw [e_sp, e_29, e_20, e_0]
  rw [hr]
  refine reaches_mat_uninit (sp + 0xa8#64) 7 (by sep_frame; exact Entails.rfl) fun ua8 hua8 => ?_
  rcases list_len7_expand hua8 with ⟨_, _, _, _, _, _, _, rfl⟩
  refine reaches_mat_uninit (sp + 0x100#64) 7 (by sep_frame; exact Entails.rfl) fun u100 hu100 => ?_
  rcases list_len7_expand hu100 with ⟨_, _, _, _, _, _, _, rfl⟩
  conv => arg 3; dsimp only [ptsToU32]
  sym_steps to 0x120
  conv in (ptsTo (sp + 0x100#64) .full _) =>
    arg 3
    dsimp only [Carbon.Pure.readSlice, Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
      List.drop, List.take, List.cons_append, List.nil_append]
    simp only [trunc32_zext64, le32_w32]
  sym_steps to 0x138
  simp only [Carbon.Pure.readSlice, Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
    List.drop, List.take, List.cons_append, List.nil_append,
    zext64_trunc8, le32_w32, le64_w64]
  sym_branch heq_rc
  · exfalso
    have hz : BitVec.ofNat 64 rcCap + 1#64 = 0#64 := beq_iff_eq.mp heq_rc
    bv_omega
  · sym_steps to 0x150
    conv in (ptsTo (sp + 0xa8#64) .full _) =>
      arg 3
      dsimp only [Carbon.Pure.readSlice, Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
        List.drop, List.take, List.cons_append, List.nil_append]
      simp only [trunc32_zext64, le32_w32]
    sym_steps to 0x16c
    simp only [Carbon.Pure.readSlice, Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
      List.drop, List.take, List.cons_append, List.nil_append,
      zext64_trunc8, le32_w32, le64_w64]
    refine reaches_forget_ptsTo (sp + 0xf0#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
    rw [ptsToUninit_add (addr := sp + 0xf0#64) (m := 4) (n := 4) (by decide),
        ptsToUninit_add (addr := sp + 0xf0#64 + 4#64) (m := 2) (n := 2) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_bind_regs r16c
    exact Reaches.mono_pre (by dsimp only [ptsToU32]; sep_frame)
      (hk r16c rfl rfl rfl rfl rfl rfl rfl rfl
        (by simp [r16c])
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by simp [r16c])
        rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 240000 in
theorem tr_step_16c_to_1dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp statePtr bufL : BitVec 64) (lenL : Nat) (w1 : BitVec 32) (selfSession : Bool)
    (rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31 : BitVec 8)
    (s120 s130 s134 : List (BitVec 8)) (b128 : BitVec 8) (dead : SepProp)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hself : (w1 != 0#32) = selfSession)
    (hs120 : s120.length = 8) (hs130 : s130.length = 4) (hs134 : s134.length = 2)
    (hsp_al : sp.toNat % 16 = 0)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64)
    (e_20 : rb.x20 = sp + 0x28#64) (e_0 : rb.x0 = statePtr)
    (e_7 : rb.x7 = BitVec.zeroExtend 64 (word32OfBytesLE s130 0))
    (e_26 : rb.x26 = BitVec.zeroExtend 64 (word16OfBytesLE s134 0))
    (e_pst : rb.pstate = Carbon.subPState w1 0#32)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r1dc : MachineRegs,
      r1dc.sp = sp → r1dc.x29 = sp + 0x190#64 →
      r1dc.x0 = statePtr → r1dc.x1 = BitVec.ofNat 64 lenL →
      r1dc.x2 = rb.x2 → r1dc.x3 = rb.x3 → r1dc.x4 = rb.x4 →
      r1dc.x5 = rb.x5 → r1dc.x6 = rb.x6 →
      r1dc.x8 = BitVec.ofNat 64 (trMaxForwardJumps selfSession) →
      r1dc.x9 = bufL →
      r1dc.x11 = rb.x11 → r1dc.x12 = rb.x12 → r1dc.x13 = rb.x13 → r1dc.x14 = rb.x14 →
      r1dc.x15 = rb.x15 → r1dc.x16 = rb.x16 →
      r1dc.x17 = BitVec.zeroExtend 64 (word32OfBytesLE s130 0) →
      r1dc.x18 = rb.x18 → r1dc.x19 = rb.x19 → r1dc.x20 = sp + 0x28#64 →
      r1dc.x21 = rb.x21 → r1dc.x22 = rb.x22 → r1dc.x23 = rb.x23 →
      r1dc.x24 = rb.x24 → r1dc.x25 = rb.x25 →
      r1dc.simd.v0 = rb.simd.v0 →
      SimdCsEq rb0 r1dc →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x1dc#64)
        (ctx ∗ regsOwn r1dc ∗
          ptsTo (sp + 0x58#64) .full (leBytes64 rb.x17) ∗
          ptsTo (sp + 0x69#64) .full s134 ∗
          ptsTo (sp + 0x6b#64) .full (leBytes64 rb.x9) ∗
          ptsTo (sp + 0x92#64) .full [BitVec.truncate 8 (rb.x14.truncate 32 >>> 16)] ∗
          ptsTo (sp + 0x97#64) .full [BitVec.truncate 8 (rb.x11 >>> 32)] ∗
          ptsTo (sp + 0x9a#64) .full [BitVec.truncate 8 (rb.x13.truncate 32 >>> 16)] ∗
          ptsTo (sp + 0x9b#64) .full s120 ∗
          ptsTo (sp + 0xa3#64) .full [b128] ∗
          ptsTo (sp + 0xa4#64) .full (leBytes32 (rb.x10.truncate 32)) ∗
          ptsTo (sp + 0xbf#64) .full [rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30] ∗
          ptsTo (sp + 0xc7#64) .full [rk31] ∗
          ptsTo (sp + 0xf0#64) .full s130 ∗
          ptsTo (sp + 0xf4#64) .full s134 ∗
          ptsTo (sp + 0x108#64) .full [rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30] ∗
          ptsTo (sp + 0x110#64) .full [rk31] ∗
          ptsTo (sp + 0x120#64) .full s120 ∗
          ptsTo (sp + 0x128#64) .full [b128] ∗
          ptsTo (sp + 0x138#64) .full s120 ∗
          ptsTo (sp + 0x140#64) .full [b128] ∗
          ptsTo (statePtr + 8#64) .full (leBytes64 bufL ++ leBytes64 (BitVec.ofNat 64 lenL)) ∗
          dead) post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x16c#64)
      (ctx ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x58#64) 8 ∗
        ptsToUninit (sp + 0x69#64) 2 ∗
        ptsToUninit (sp + 0x6b#64) 8 ∗
        ptsToUninit (sp + 0x92#64) 1 ∗
        ptsToUninit (sp + 0x97#64) 1 ∗
        ptsToUninit (sp + 0x9a#64) 1 ∗
        ptsToUninit (sp + 0x9b#64) 8 ∗
        ptsToUninit (sp + 0xa3#64) 1 ∗
        ptsToUninit (sp + 0xa4#64) 4 ∗
        ptsToUninit (sp + 0xbf#64) 8 ∗
        ptsToUninit (sp + 0xc7#64) 1 ∗
        ptsToUninit (sp + 0xf0#64) 4 ∗
        ptsToUninit (sp + 0xf4#64) 2 ∗
        ptsTo (sp + 0x108#64) .full [rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30] ∗
        ptsTo (sp + 0x110#64) .full [rk31] ∗
        ptsTo (sp + 0x120#64) .full s120 ∗
        ptsTo (sp + 0x128#64) .full [b128] ∗
        ptsToUninit (sp + 0x138#64) 8 ∗
        ptsToUninit (sp + 0x140#64) 1 ∗
        ptsTo (statePtr + 8#64) .full (leBytes64 bufL ++ leBytes64 (BitVec.ofNat 64 lenL)) ∗
        dead) post := by
  have hr : rb =
      { rb with
        sp := sp, x29 := sp + 0x190#64, x20 := sp + 0x28#64, x0 := statePtr
        x7 := BitVec.zeroExtend 64 (word32OfBytesLE s130 0)
        x26 := BitVec.zeroExtend 64 (word16OfBytesLE s134 0)
        pstate := Carbon.subPState w1 0#32 } := by
    cases rb; dsimp only at e_sp e_29 e_20 e_0 e_7 e_26 e_pst ⊢
    rw [e_sp, e_29, e_20, e_0, e_7, e_26, e_pst]
  rw [hr]
  sym_steps to 0x1d8
  refine Carbon.step_atom_pure_noReloc (off := 0x1d8) hcode
    (by decide) bound_tr_1d8 noreloc_tr_1d8 (by decide)
    decode_tr_1d8 (eval_csinv_1d8 _ _ w1 selfSession hself rfl rfl) ?_
  rw [BitVec.add_assoc]
  conv => arg 2; arg 2; change 0x1dc#64
  simp only [List.drop,
    zext64_trunc8, trunc16_zext64,
    le64_w64,
    List.take_of_length_le (Nat.le_of_eq hs120),
    List.take_of_length_le (Nat.le_of_eq hs130),
    List.take_of_length_le (Nat.le_of_eq hs134),
    Carbon.Pure.leBytes64_word64OfBytesLE (xs := s120) (off := 0) (by omega),
    Carbon.Pure.leBytes32_word32OfBytesLE (xs := s130) (off := 0) (by omega),
    Carbon.Pure.leBytes16_word16OfBytesLE (xs := s134) (off := 0) (by omega)]
  have hb128 : BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b128 &&& 1095216660735#64))) = b128 := by
    ext i hi; simp
  have hlhs_shr16 : ∀ w : BitVec 32,
      BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 w >>> 16))) =
      BitVec.truncate 8 (w >>> 16) := by
    intro w; ext i hi; simp [BitVec.getLsbD_ushiftRight]; omega
  simp only [hb128, hlhs_shr16]
  sym_bind_regs r1dc
  exact Reaches.mono_pre (by sep_frame)
    (hk r1dc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
      (by simp [r1dc])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 240000 in
theorem tr_step_1dc_to_23c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp statePtr bufL rcBuf pqBuf : BitVec 64) (lenL rcCap rcLen pqCap pqLen : Nat)
    (prev : BitVec 32) (selfSession : Bool)
    (s130 : List (BitVec 8)) (dead : SepProp)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hs130 : s130.length = 4)
    (hsp_al : sp.toNat % 16 = 0)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64)
    (e_20 : rb.x20 = sp + 0x28#64) (e_0 : rb.x0 = statePtr)
    (e_1 : rb.x1 = BitVec.ofNat 64 lenL)
    (e_5 : rb.x5 = BitVec.zeroExtend 64 prev)
    (e_6 : rb.x6 = BitVec.ofNat 64 rcCap)
    (e_8 : rb.x8 = BitVec.ofNat 64 (trMaxForwardJumps selfSession))
    (e_9 : rb.x9 = bufL)
    (e_17 : rb.x17 = BitVec.zeroExtend 64 (word32OfBytesLE s130 0))
    (e_24 : rb.x24 = rcBuf) (e_25 : rb.x25 = BitVec.ofNat 64 rcLen)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r23c : MachineRegs,
      r23c.sp = sp → r23c.x29 = sp + 0x190#64 →
      r23c.x0 = bufL → r23c.x1 = BitVec.ofNat 64 lenL →
      r23c.x8 = sp + 0x150#64 →
      r23c.x19 = rb.x19 →
      r23c.x20 = BitVec.ofNat 64 pqCap → r23c.x21 = pqBuf →
      r23c.x22 = statePtr → r23c.x23 = rb.x23 →
      r23c.x24 = BitVec.ofNat 64 pqLen →
      SimdCsEq rb0 r23c →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x23c#64)
        (ctx ∗ regsOwn r23c ∗
          ptsTo (sp + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf) ∗
          ptsTo (sp + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 rcLen)) ∗
          ptsTo (sp + 0x40#64) .full (leBytes64 rb.x2) ∗
          ptsTo (sp + 0x48#64) .full (leBytes64 rb.x3 ++ leBytes64 rb.x4) ∗
          ptsTo (sp + 0x64#64) .full [rb.x18.truncate 8] ∗
          ptsTo (sp + 0x65#64) .full s130 ∗
          ptsTo (sp + 0x73#64) .full (leBytes128 rb.simd.v0) ∗
          ptsTo (sp + 0x83#64) .full [rb.x12.truncate 8] ∗
          ptsTo (sp + 0x84#64) .full (leBytes32 (rb.x15.truncate 32)) ∗
          ptsTo (sp + 0x88#64) .full (leBytes64 rb.x16) ∗
          ptsTo (sp + 0x90#64) .full (leBytes16 (rb.x14.truncate 16)) ∗
          ptsTo (sp + 0x93#64) .full (leBytes32 (rb.x11.truncate 32)) ∗
          ptsTo (sp + 0x98#64) .full (leBytes16 (rb.x13.truncate 16)) ∗
          ptsTo (sp + 0xaf#64) .full (leBytes64 rb.x22) ∗
          ptsTo (sp + 0xb7#64) .full (leBytes64 rb.x21) ∗
          ptsTo (sp + 0xc8#64) .full (leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession))) ∗
          ptsTo (sp + 0xd0#64) .full (leBytes32 prev) ∗
          ptsTo (statePtr + 0x78#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
          ptsTo (statePtr + 0x88#64) .full (leBytes64 0#64) ∗
          dead) post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x1dc#64)
      (ctx ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x28#64) 16 ∗
        ptsToUninit (sp + 0x38#64) 16 ∗
        ptsToUninit (sp + 0x48#64) 16 ∗
        ptsToUninit (sp + 0x64#64) 1 ∗
        ptsToUninit (sp + 0x65#64) 4 ∗
        ptsToUninit (sp + 0x73#64) 16 ∗
        ptsToUninit (sp + 0x83#64) 1 ∗
        ptsToUninit (sp + 0x84#64) 4 ∗
        ptsToUninit (sp + 0x88#64) 8 ∗
        ptsToUninit (sp + 0x90#64) 2 ∗
        ptsToUninit (sp + 0x93#64) 4 ∗
        ptsToUninit (sp + 0x98#64) 2 ∗
        ptsToUninit (sp + 0xaf#64) 8 ∗
        ptsToUninit (sp + 0xb7#64) 8 ∗
        ptsToUninit (sp + 0xc8#64) 8 ∗
        ptsToUninit (sp + 0xd0#64) 4 ∗
        ptsTo (statePtr + 0x78#64) .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗
        ptsToU64 (statePtr + 0x88#64) .full (BitVec.ofNat 64 pqLen) ∗
        dead) post := by
  have hr : rb =
      { rb with
        sp := sp, x29 := sp + 0x190#64, x20 := sp + 0x28#64, x0 := statePtr
        x1 := BitVec.ofNat 64 lenL, x5 := BitVec.zeroExtend 64 prev
        x6 := BitVec.ofNat 64 rcCap
        x8 := BitVec.ofNat 64 (trMaxForwardJumps selfSession)
        x9 := bufL
        x17 := BitVec.zeroExtend 64 (word32OfBytesLE s130 0)
        x24 := rcBuf, x25 := BitVec.ofNat 64 rcLen } := by
    cases rb
    dsimp only at e_sp e_29 e_20 e_0 e_1 e_5 e_6 e_8 e_9 e_17 e_24 e_25 ⊢
    rw [e_sp, e_29, e_20, e_0, e_1, e_5, e_6, e_8, e_9, e_17, e_24, e_25]
  rw [hr]
  conv => arg 3; dsimp only [ptsToU64]
  sym_steps to 0x23c
  simp only [List.drop,
    Carbon.Pure.leBytes32_word32OfBytesLE (xs := s130) (off := 0) (by omega),
    List.take_of_length_le (Nat.le_of_eq hs130)]
  have hsplit38 :
      ptsTo (sp + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 rcLen) ++ leBytes64 rb.x2) =
      (ptsTo (sp + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 rcLen)) ∗
        ptsTo (sp + 0x40#64) .full (leBytes64 rb.x2)) := by
    rw [ptsTo_append (by simp),
        show (leBytes64 (BitVec.ofNat 64 rcLen)).length = 8 from rfl,
        show (sp + 0x38#64) + 8#64 = sp + 0x40#64 by bv_omega]
  rw [hsplit38]
  sym_bind_regs r23c
  exact Reaches.mono_pre (by sep_frame)
    (hk r23c rfl rfl rfl rfl (by dsimp only [r23c]; bv_omega)
      rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

/-! ## 3. Joining the `104`-Byte `scBytes104` + `32`-Byte `rkBytes` + `16`-Byte Tail into `rsTail152` -/

theorem join_rsTail152 (sp : BitVec 64)
    (x2 x3 x4 x17 : BitVec 64) (w8_60 : BitVec 32)
    (b18 : BitVec 8) (s130 s134 : List (BitVec 8)) (x9 : BitVec 64) (q0 : BitVec 128)
    (b12 : BitVec 8) (w15 : BitVec 32) (x16 : BitVec 64) (w14 : BitVec 32)
    (x11 : BitVec 64) (w13 : BitVec 32) (s120 : List (BitVec 8)) (b128 : BitVec 8)
    (w10 : BitVec 32)
    (rkBytes pad4 : List (BitVec 8)) (selfSession : Bool) (prev : BitVec 32)
    (hsp_bound : sp.toNat + 496 ≤ 2 ^ 64)
    (hs130 : s130.length = 4) (hs134 : s134.length = 2) (hs120 : s120.length = 8)
    (hrk32 : rkBytes.length = 32) (hpad4 : pad4.length = 4) :
    (ptsTo (sp + 0x40#64) .full (leBytes64 x2) ∗
      ptsTo (sp + 0x48#64) .full (leBytes64 x3 ++ leBytes64 x4) ∗
      ptsTo (sp + 0x58#64) .full (leBytes64 x17) ∗
      ptsTo (sp + 0x60#64) .full (leBytes32 w8_60) ∗
      ptsTo (sp + 0x64#64) .full [b18] ∗
      ptsTo (sp + 0x65#64) .full s130 ∗
      ptsTo (sp + 0x69#64) .full s134 ∗
      ptsTo (sp + 0x6b#64) .full (leBytes64 x9) ∗
      ptsTo (sp + 0x73#64) .full (leBytes128 q0) ∗
      ptsTo (sp + 0x83#64) .full [b12] ∗
      ptsTo (sp + 0x84#64) .full (leBytes32 w15) ∗
      ptsTo (sp + 0x88#64) .full (leBytes64 x16) ∗
      ptsTo (sp + 0x90#64) .full (leBytes16 (w14.truncate 16)) ∗
      ptsTo (sp + 0x92#64) .full [BitVec.truncate 8 (w14 >>> 16)] ∗
      ptsTo (sp + 0x93#64) .full (leBytes32 (x11.truncate 32)) ∗
      ptsTo (sp + 0x97#64) .full [BitVec.truncate 8 (x11 >>> 32)] ∗
      ptsTo (sp + 0x98#64) .full (leBytes16 (w13.truncate 16)) ∗
      ptsTo (sp + 0x9a#64) .full [BitVec.truncate 8 (w13 >>> 16)] ∗
      ptsTo (sp + 0x9b#64) .full s120 ∗
      ptsTo (sp + 0xa3#64) .full [b128] ∗
      ptsTo (sp + 0xa4#64) .full (leBytes32 w10) ∗
      ptsTo (sp + 0xa8#64) .full (rkBytes.take 7) ∗
      ptsTo (sp + 0xaf#64) .full (rkBytes.drop 7 |>.take 8) ∗
      ptsTo (sp + 0xb7#64) .full (rkBytes.drop 15 |>.take 8) ∗
      ptsTo (sp + 0xbf#64) .full (rkBytes.drop 23 |>.take 8) ∗
      ptsTo (sp + 0xc7#64) .full (rkBytes.drop 31 |>.take 1) ∗
      ptsTo (sp + 0xc8#64) .full (leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession))) ∗
      ptsTo (sp + 0xd0#64) .full (leBytes32 prev) ∗
      ptsTo (sp + 0xd4#64) .full pad4) ⊢
    ptsTo (sp + 0x40#64) .full
      (assembledSc104 x2 x3 x4 x17 w8_60 b18 s130 s134 x9 q0 b12 w15 x16 w14 x11 w13 s120 b128 w10 ++
        (rkBytes ++ (leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ++
          (leBytes32 prev ++ pad4)))) := by
  have _ := hsp_bound
  have l128 : ∀ w : BitVec 128, (leBytes128 w).length = 16 := fun _ => rfl
  have l64 : ∀ w : BitVec 64, (leBytes64 w).length = 8 := fun _ => rfl
  have l32 : ∀ w : BitVec 32, (leBytes32 w).length = 4 := fun _ => rfl
  have l16 : ∀ w : BitVec 16, (leBytes16 w).length = 2 := fun _ => rfl
  have lrk0 : (rkBytes.take 7).length = 7 := by simp [hrk32]
  have lrk1 : (rkBytes.drop 7 |>.take 8).length = 8 := by simp [hrk32]
  have lrk2 : (rkBytes.drop 15 |>.take 8).length = 8 := by simp [hrk32]
  have lrk3 : (rkBytes.drop 23 |>.take 8).length = 8 := by simp [hrk32]
  have lrk4 : (rkBytes.drop 31 |>.take 1).length = 1 := by simp [hrk32]
  have hrk_cat :
      ((((rkBytes.take 7) ++ (rkBytes.drop 7 |>.take 8)) ++ (rkBytes.drop 15 |>.take 8)) ++
        (rkBytes.drop 23 |>.take 8)) ++ (rkBytes.drop 31 |>.take 1) = rkBytes := by
    rcases SessionBuild1.list_len32_expand hrk32 with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
       _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    rfl
  have h104 := assembledSc104_length x2 x3 x4 x17 w8_60 b18 x9 q0 b12 w15 x16 w14 x11 w13 b128 w10
    hs130 hs134 hs120
  simp only [← sepConj_assoc]
  rw [join_pts (sp + 0x40#64) (sp + 0x48#64) _ _
        (by simp only [l64, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, l64]; omega),
      join_pts (sp + 0x40#64) (sp + 0x58#64) _ _
        (by simp only [List.length_append, l64, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, l64]; omega),
      join_pts (sp + 0x40#64) (sp + 0x60#64) _ _
        (by simp only [List.length_append, l64, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, l64, l32]; omega),
      join_pts (sp + 0x40#64) (sp + 0x64#64) _ _
        (by simp only [List.length_append, l64, l32, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l64, l32]; omega),
      join_pts (sp + 0x40#64) (sp + 0x65#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l64, l32, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l64, l32, hs130]; omega),
      join_pts (sp + 0x40#64) (sp + 0x69#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l64, l32, hs130, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l64, l32, hs130, hs134]; omega),
      join_pts (sp + 0x40#64) (sp + 0x6b#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l64, l32, hs130, hs134, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l64, l32, hs130, hs134]; omega),
      join_pts (sp + 0x40#64) (sp + 0x73#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l64, l32, hs130, hs134, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, hs130, hs134]; omega),
      join_pts (sp + 0x40#64) (sp + 0x83#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, hs130, hs134, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, hs130, hs134]; omega),
      join_pts (sp + 0x40#64) (sp + 0x84#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, hs130, hs134, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, hs130, hs134]; omega),
      join_pts (sp + 0x40#64) (sp + 0x88#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, hs130, hs134, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, hs130, hs134]; omega),
      join_pts (sp + 0x40#64) (sp + 0x90#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, hs130, hs134, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134]; omega),
      join_pts (sp + 0x40#64) (sp + 0x92#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134]; omega),
      join_pts (sp + 0x40#64) (sp + 0x93#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134]; omega),
      join_pts (sp + 0x40#64) (sp + 0x97#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134]; omega),
      join_pts (sp + 0x40#64) (sp + 0x98#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134]; omega),
      join_pts (sp + 0x40#64) (sp + 0x9a#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134]; omega),
      join_pts (sp + 0x40#64) (sp + 0x9b#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134, hs120]; omega),
      join_pts (sp + 0x40#64) (sp + 0xa3#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134, hs120, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134, hs120]; omega),
      join_pts (sp + 0x40#64) (sp + 0xa4#64) _ _
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134, hs120, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, List.length_cons, List.length_nil, l128, l64, l32, l16, hs130, hs134, hs120]; omega)]
  have heq_sc : (((((((((((((((((((leBytes64 x2 ++ (leBytes64 x3 ++ leBytes64 x4)) ++ leBytes64 x17) ++
      leBytes32 w8_60) ++ [b18]) ++ s130) ++ s134) ++ leBytes64 x9) ++ leBytes128 q0) ++
      [b12]) ++ leBytes32 w15) ++ leBytes64 x16) ++ leBytes16 (w14.truncate 16)) ++
      [BitVec.truncate 8 (w14 >>> 16)]) ++ leBytes32 (x11.truncate 32)) ++
      [BitVec.truncate 8 (x11 >>> 32)]) ++ leBytes16 (w13.truncate 16)) ++
      [BitVec.truncate 8 (w13 >>> 16)]) ++ s120) ++ [b128]) ++ leBytes32 w10 =
      assembledSc104 x2 x3 x4 x17 w8_60 b18 s130 s134 x9 q0 b12 w15 x16 w14 x11 w13 s120 b128 w10 := by
    dsimp only [assembledSc104]
    simp only [List.append_assoc]
  rw [heq_sc,
      join_pts (sp + 0x40#64) (sp + 0xa8#64) _ _
        (by simp only [h104, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [h104, lrk0]; omega),
      join_pts (sp + 0x40#64) (sp + 0xaf#64) _ _
        (by simp only [List.length_append, h104, lrk0, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, h104, lrk0, lrk1]; omega),
      join_pts (sp + 0x40#64) (sp + 0xb7#64) _ _
        (by simp only [List.length_append, h104, lrk0, lrk1, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, h104, lrk0, lrk1, lrk2]; omega),
      join_pts (sp + 0x40#64) (sp + 0xbf#64) _ _
        (by simp only [List.length_append, h104, lrk0, lrk1, lrk2, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, h104, lrk0, lrk1, lrk2, lrk3]; omega),
      join_pts (sp + 0x40#64) (sp + 0xc7#64) _ _
        (by simp only [List.length_append, h104, lrk0, lrk1, lrk2, lrk3, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, h104, lrk0, lrk1, lrk2, lrk3, lrk4]; omega),
      List.append_assoc (assembledSc104 ..), List.append_assoc (assembledSc104 ..),
      List.append_assoc (assembledSc104 ..), List.append_assoc (assembledSc104 ..),
      hrk_cat,
      join_pts (sp + 0x40#64) (sp + 0xc8#64) _ _
        (by simp only [List.length_append, h104, hrk32, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, h104, hrk32, l64]; omega),
      join_pts (sp + 0x40#64) (sp + 0xd0#64) _ _
        (by simp only [List.length_append, h104, hrk32, l64, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, h104, hrk32, l64, l32]; omega),
      join_pts (sp + 0x40#64) (sp + 0xd4#64) _ _
        (by simp only [List.length_append, h104, hrk32, l64, l32, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [List.length_append, h104, hrk32, l64, l32, hpad4]; omega)]
  simp only [List.append_assoc]
  exact Entails.rfl

end LibsignalBinary.Proofs.Protocol.TripleRatchet11d
