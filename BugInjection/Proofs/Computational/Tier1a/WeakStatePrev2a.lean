/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a
import BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1d

/-!
# `Historical/WeakState` Archived-Session Saved Regs & Tag Dispatch (`WeakStatePrev2a`)

Ports `MdpMergeSavedRegs` (`spF := rb0.sp - 0xce0#64`, `x21 = spF + 0x930#64`,
`x27 = spF + 0xa90#64`, `x29 = spF + 0xc80#64`) and the tag-dispatch lemmas
(`ws_step_tag_from_20f4` / `ws_step_tag_from_20e8`) to `WeakState`'s `-0x60`-shifted
`wsMdpWin_209c` sub-atom without `CliHrmLoadedCtx`.
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToU128 StackBelow regsOwn Reaches
  pure_sepConj_intro_left ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  messageDecryptPrekeyClosureAtom messageDecryptPrekeyJtAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SimdV10To15Eq simdV10To15Eq_step
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpArgs simdV10To15Eq_upd liftMdpAtomOk
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  decodeVarint_tag_byte
  handshakeDecodeVarintSomeSpec_frameX16 handshakeDecodeVarintSomeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  chainMergeSubStack chainMergeSubStack_bounds
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2a (
  cst16_20_u128_split
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms (
  WeakStateDecryptPrekeyCtx wsMdpWin_1f20 wsMdpWin_209c wsMdpWin_2408
  wsMdpWin_2540 wsMdpWin_25ac
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase (
  WeakStatePlacement reaches_with_wsMdp reaches_with_ws_jt_sub
  ws_handshake_decode_varint_some_ok
)
open BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1d (reaches_cursor_bd)

attribute [local simp]
  handshakeDecodeVarintSomeSpec_frameX16 handshakeDecodeVarintSomeSpec_frameX30

/-- Callee-saved register bundle preserved across `WeakState`'s `+0x20e8`
`SessionStructure` merge loop. Slot indices match clean `MdpMergeSavedRegs`
(`slot 5` holds `x27 = spF + 0xa90#64` where clean held `x23 = spF + 0xaa0#64`;
`slot 9` holds `x21 = spF + 0x930#64` where clean held `x27 = spF + 0x940#64`). -/
def MdpMergeSavedRegs (rb0 : MachineRegs) (a : MdpArgs) (prevBuf : BitVec 64)
    (r : MachineRegs) : Prop :=
  let spF := rb0.sp - 0xce0#64
  r.sp = spF ∧
  r.x19 = a.futPtr ∧
  r.x20 = a.pollSretPtr ∧
  True ∧
  r.x27 = spF + 0xa90#64 ∧
  r.x24 = spF + 0x930#64 ∧
  r.x25 = 0#64 ∧
  r.x26 = prevBuf ∧
  r.x21 = spF + 0x930#64 ∧
  r.x28 = 1#64 ∧
  r.x29 = spF + 0xc80#64 ∧
  SimdV10To15Eq rb0 r

theorem mdpMergeSavedRegs_upd {rb0 : MachineRegs} {a : MdpArgs} {prevBuf : BitVec 64}
    {r1 : MachineRegs} (r2 : MachineRegs) (hs : MdpMergeSavedRegs rb0 a prevBuf r1)
    (hsp : r2.sp = rb0.sp - 0xce0#64 := by rfl) (hx19 : r2.x19 = r1.x19 := by rfl)
    (hx20 : r2.x20 = r1.x20 := by rfl) (hx27 : r2.x27 = r1.x27 := by rfl)
    (hx24 : r2.x24 = r1.x24 := by rfl) (hx25 : r2.x25 = r1.x25 := by rfl)
    (hx26 : r2.x26 = r1.x26 := by rfl) (hx21 : r2.x21 = r1.x21 := by rfl)
    (hx28 : r2.x28 = r1.x28 := by rfl)
    (hx29 : r2.x29 = (rb0.sp - 0xce0#64) + 0xc80#64 := by rfl)
    (h10 : r2.simd.v10 = r1.simd.v10 := by rfl) (h11 : r2.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : r2.simd.v12 = r1.simd.v12 := by rfl) (h13 : r2.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : r2.simd.v14 = r1.simd.v14 := by rfl) (h15 : r2.simd.v15 = r1.simd.v15 := by rfl) :
    MdpMergeSavedRegs rb0 a prevBuf r2 :=
  ⟨hsp, hx19.trans hs.2.1, hx20.trans hs.2.2.1, trivial,
   hx27.trans hs.2.2.2.2.1, hx24.trans hs.2.2.2.2.2.1, hx25.trans hs.2.2.2.2.2.2.1,
   hx26.trans hs.2.2.2.2.2.2.2.1, hx21.trans hs.2.2.2.2.2.2.2.2.1,
   hx28.trans hs.2.2.2.2.2.2.2.2.2.1, hx29,
   simdV10To15Eq_upd hs.2.2.2.2.2.2.2.2.2.2.2 h10 h11 h12 h13 h14 h15⟩

theorem mdpMergeSavedRegs_call {rb0 : MachineRegs} {a : MdpArgs} {prevBuf : BitVec 64}
    {rPre rCall rPost : MachineRegs} (hs : MdpMergeSavedRegs rb0 a prevBuf rPre)
    (hcs : CalleeSavedPreserved rCall rPost)
    (hsp : rCall.sp = rb0.sp - 0xce0#64 := by rfl) (hx19 : rCall.x19 = rPre.x19 := by rfl)
    (hx20 : rCall.x20 = rPre.x20 := by rfl) (hx27 : rCall.x27 = rPre.x27 := by rfl)
    (hx24 : rCall.x24 = rPre.x24 := by rfl) (hx25 : rCall.x25 = rPre.x25 := by rfl)
    (hx26 : rCall.x26 = rPre.x26 := by rfl) (hx21 : rCall.x21 = rPre.x21 := by rfl)
    (hx28 : rCall.x28 = rPre.x28 := by rfl)
    (hx29 : rCall.x29 = (rb0.sp - 0xce0#64) + 0xc80#64 := by rfl)
    (h10 : rCall.simd.v10 = rPre.simd.v10 := by rfl) (h11 : rCall.simd.v11 = rPre.simd.v11 := by rfl)
    (h12 : rCall.simd.v12 = rPre.simd.v12 := by rfl) (h13 : rCall.simd.v13 = rPre.simd.v13 := by rfl)
    (h14 : rCall.simd.v14 = rPre.simd.v14 := by rfl) (h15 : rCall.simd.v15 = rPre.simd.v15 := by rfl) :
    MdpMergeSavedRegs rb0 a prevBuf rPost :=
  ⟨hcs.sp_eq.trans hsp, hcs.x19_eq.trans (hx19.trans hs.2.1),
   hcs.x20_eq.trans (hx20.trans hs.2.2.1), trivial,
   hcs.x27_eq.trans (hx27.trans hs.2.2.2.2.1), hcs.x24_eq.trans (hx24.trans hs.2.2.2.2.2.1),
   hcs.x25_eq.trans (hx25.trans hs.2.2.2.2.2.2.1), hcs.x26_eq.trans (hx26.trans hs.2.2.2.2.2.2.2.1),
   hcs.x21_eq.trans (hx21.trans hs.2.2.2.2.2.2.2.2.1),
   hcs.x28_eq.trans (hx28.trans hs.2.2.2.2.2.2.2.2.2.1),
   hcs.x29_eq.trans hx29,
   simdV10To15Eq_step hs.2.2.2.2.2.2.2.2.2.2.2 hcs h10 h11 h12 h13 h14 h15⟩

set_option maxHeartbeats 400000 in
/-- Steps `+0x20f4..+0x2140` inside `wsMdpWin_209c` (`startOff = 0x209c`), decoding a
1-byte protobuf tag `tagByte` (`< 128`) and dispatching through `messageDecryptPrekeyJtAtom[idx]`
to `0x209c + targetLocalOff`. -/
theorem mdp_step_tag_from_20f4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (a : MdpArgs)
    (tagByte : BitVec 8) (tagVal wireVal : BitVec 64) (idx targetLocalOff : Nat)
    (prevBuf curPtr : BitVec 64) (dq : Dfrac) (afterTag : List (BitVec 8))
    (rem pa sa : Nat) (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 240 + chainMergeSubStack m pops ≤ rem)
    (htag_lt : tagByte.toNat < 128) (htag_ze : tagByte.zeroExtend 64 = tagVal)
    (hwire_eq : tagVal &&& 7#64 = wireVal) (hwire_lt : wireVal < 6#64)
    (hfn_nz : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 tagVal) >>> 3) ≠ 0#32)
    (hidx_eq : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 tagVal) >>> 3) - 1#32).zeroExtend 64 =
      BitVec.ofNat 64 idx)
    (hidx_le : idx ≤ 14)
    (hjt_pc : ∀ jtStart : BitVec 64,
      (jtStart + 0xa8#64) + ((messageDecryptPrekeyJtAtom.bytes.getD idx 0#8).zeroExtend 64 <<< 2) =
        jtStart + BitVec.ofNat 64 targetLocalOff)
    (hlen62 : (tagByte :: afterTag).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : MdpMergeSavedRegs rb0 a prevBuf r)
    (hk : ∀ rJt : MachineRegs,
      MdpMergeSavedRegs rb0 a prevBuf rJt →
      rJt.x0 = wireVal → rJt.x22 = tagVal →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + BitVec.ofNat 64 (0x209c + targetLocalOff))
        (ctx ∗ regsOwn rJt ∗ StackBelow (rb0.sp - 0xce0#64) rem ∗
          CliProstBufCursorOwn ((rb0.sp - 0xce0#64) + 0xbe8#64) ((rb0.sp - 0xce0#64) + 0x920#64)
            (curPtr + 1#64) afterTag ∗
          ptsTo (curPtr + 1#64) dq afterTag ∗
          m.Heap pa sa ∗ (ptsTo curPtr dq [tagByte] ∗ Frame)) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x20f4#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        CliProstBufCursorOwn (spF + 0xbe8#64) (spF + 0x920#64) curPtr (tagByte :: afterTag) ∗
        ptsTo curPtr dq (tagByte :: afterTag) ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hspF_bd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hdec_st := (chainMergeSubStack_bounds m pops).1
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hcur_bd => ?_
  refine reaches_with_wsMdp wsMdpWin_209c 0x209c 0x58 hpl.no_veneers hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hsub; have _ := hven wsMdpWin_209c.id 0x5c
  refine reaches_with_ws_jt_sub hctx idx hidx_le (AtomSep.sepConj_elim_right _ _) ?_
  intro plSub
  have hsp_r := hs.1; have hx29_r := hs.2.2.2.2.2.2.2.2.2.2.1
  have hr_eq : r = { r with sp := spF, x29 := spF + 0xc80#64 } := by
    cases r; dsimp [spF] at hsp_r hx29_r; subst hsp_r hx29_r; rfl
  rw [hr_eq]; dsimp only [spF]
  sym_steps
  rw [show ((rb0.sp - 0xce0#64) + 0xc80#64) - 152#64 = (rb0.sp - 0xce0#64) + 0xbe8#64 by bv_omega]
  have hd_tag : CryptoVerification.LibsignalProtoCodec.decodeVarint (tagByte :: afterTag) =
      some (tagVal, afterTag) := by rw [← htag_ze]; exact decodeVarint_tag_byte htag_lt afterTag
  have hlen_c0 : afterTag.length + 1 < 2 ^ 64 := by simp at hlen62; omega
  have hcall_tag := liftMdpAtomOk wsMdpWin_209c 0x209c
    (ws_handshake_decode_varint_some_ok m ((rb0.sp - 0xce0#64) + 0xbe8#64) ((rb0.sp - 0xce0#64) + 0x920#64) curPtr dq
      (tagByte :: afterTag) afterTag tagVal pa sa hpl hctx hwire
      (hslow ((rb0.sp - 0xce0#64) + 0xbe8#64) ((rb0.sp - 0xce0#64) + 0x920#64) curPtr .full dq (tagByte :: afterTag) pa sa))
  sym_call hcall_tag
  have hcs1 : CalleeSavedPreserved _ _ := ‹_›
  have hs1 := mdpMergeSavedRegs_call hs hcs1
  sym_open_inv as ⟨hx0_1, hx1_1⟩
  rw [show afterTag.length + 1 - afterTag.length = 1 by omega, show BitVec.ofNat 64 1 = 1#64 from rfl]
  have hsplit1 : ptsTo curPtr dq (tagByte :: afterTag) =
      (ptsTo curPtr dq [tagByte] ∗ ptsTo (curPtr + 1#64) dq afterTag) := by
    simpa using ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [tagByte]) (bs2 := afterTag) (by simp; omega)
  rw [hsplit1, hx0_1, hx1_1]
  have hhi32 : tagVal >>> 32 = 0#64 := by
    rw [← htag_ze]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth_of_le (by decide)]
    change tagByte.toNat / 2 ^ 32 = 0; omega
  sym_steps; sym_branch hb1
  · exfalso; revert hb1
    simp [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, hhi32]
  · sym_steps; sym_branch hb2
    · exfalso
      have hge : 6#64 ≤ wireVal := by simpa [hwire_eq] using hb2
      have : ¬ (6#64 ≤ wireVal) := by bv_omega
      exact this hge
    · have hsw : ∀ v : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 v) = v :=
        fun v => BitVec.eq_of_toNat_eq (by simp)
      sym_steps; sym_branch hb3
      · exfalso
        simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte,
          hsw, beq_iff_eq] at hb3
        exact hfn_nz hb3
      · sym_steps 1
        simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte, hsw]
        rw [show BitVec.truncate 32 1#64 = 1#32 from rfl, hidx_eq]
        sym_steps 1; sym_branch hb4
        · exfalso
          have hgt14 : 14#32 < BitVec.truncate 32 (BitVec.ofNat 64 idx) := by simpa using hb4
          rw [BitVec.lt_def, show (14#32 : BitVec 32).toNat = 14 from rfl,
            BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)] at hgt14
          omega
        · sym_steps to 0xa4
          sym_step
          let plSub := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_209c.id 0x209c
          rw [hjt_pc (plSub.atomAddr wsMdpWin_209c.id)]
          sym_bind_regs rJt
          refine reaches_exit_sub pl ctx (BitVec.ofNat 64 (0x209c + targetLocalOff))
            (hpc := by
              dsimp only [plSub]
              rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]
              exact congrArg (pl.atomAddr messageDecryptPrekeyClosureAtom.id + ·)
                (BitVec.ofNat_add 0x209c targetLocalOff).symm) ?_
          have hsJt : MdpMergeSavedRegs rb0 a prevBuf rJt :=
            ⟨rfl, hs.2.1, hs.2.2.1, trivial, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
             hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
             hs.2.2.2.2.2.2.2.2.2.1, rfl, simdV10To15Eq_upd hs1.2.2.2.2.2.2.2.2.2.2.2⟩
          refine Reaches.mono_pre (by sep_frame)
            (hk rJt hsJt (by dsimp [rJt]; exact hwire_eq) rfl)

/-- Steps `+0x20e8..+0x20f4` (checking `afterTag.length + 1 ≠ 0`) and invokes `mdp_step_tag_from_20f4`. -/
theorem mdp_step_tag_from_20e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (a : MdpArgs)
    (tagByte : BitVec 8) (tagVal wireVal : BitVec 64) (idx targetLocalOff : Nat)
    (prevBuf curPtr : BitVec 64) (dq : Dfrac) (afterTag : List (BitVec 8))
    (rem pa sa : Nat) (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 240 + chainMergeSubStack m pops ≤ rem)
    (htag_lt : tagByte.toNat < 128) (htag_ze : tagByte.zeroExtend 64 = tagVal)
    (hwire_eq : tagVal &&& 7#64 = wireVal) (hwire_lt : wireVal < 6#64)
    (hfn_nz : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 tagVal) >>> 3) ≠ 0#32)
    (hidx_eq : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 tagVal) >>> 3) - 1#32).zeroExtend 64 =
      BitVec.ofNat 64 idx)
    (hidx_le : idx ≤ 14)
    (hjt_pc : ∀ jtStart : BitVec 64,
      (jtStart + 0xa8#64) + ((messageDecryptPrekeyJtAtom.bytes.getD idx 0#8).zeroExtend 64 <<< 2) =
        jtStart + BitVec.ofNat 64 targetLocalOff)
    (hlen62 : (tagByte :: afterTag).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : MdpMergeSavedRegs rb0 a prevBuf r)
    (hk : ∀ rJt : MachineRegs,
      MdpMergeSavedRegs rb0 a prevBuf rJt →
      rJt.x0 = wireVal → rJt.x22 = tagVal →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + BitVec.ofNat 64 (0x209c + targetLocalOff))
        (ctx ∗ regsOwn rJt ∗ StackBelow (rb0.sp - 0xce0#64) rem ∗
          CliProstBufCursorOwn ((rb0.sp - 0xce0#64) + 0xbe8#64) ((rb0.sp - 0xce0#64) + 0x920#64)
            (curPtr + 1#64) afterTag ∗
          ptsTo (curPtr + 1#64) dq afterTag ∗
          m.Heap pa sa ∗ (ptsTo curPtr dq [tagByte] ∗ Frame)) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x20e8#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
        CliProstBufCursorOwn (spF + 0xbe8#64) (spF + 0x920#64) curPtr (tagByte :: afterTag) ∗
        ptsTo curPtr dq (tagByte :: afterTag) ∗
        m.Heap pa sa ∗ Frame) post := by
  intro spF
  have hspF_bd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hcur_bd => ?_
  refine reaches_with_wsMdp wsMdpWin_209c 0x209c 0x4c hpl.no_veneers hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub
  have hsp_r := hs.1; have hx29_r := hs.2.2.2.2.2.2.2.2.2.2.1
  have hr_eq : r = { r with sp := spF, x29 := spF + 0xc80#64 } := by
    cases r; dsimp [spF] at hsp_r hx29_r; subst hsp_r hx29_r; rfl
  rw [hr_eq]
  sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
  dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 3
  sym_branch hcbz
  · exfalso
    have h0 := (ofNat64_eq_zero_iff (by simp at hlen62 ⊢; omega)).mp hcbz
    simp at h0
  · sym_bind_regs r54
    refine reaches_exit_sub pl ctx 0x20f4#64 ?_
    have hpack_c :
        (ptsToU64 ((rb0.sp - 0xce0#64) + 0xbe8#64) .full ((rb0.sp - 0xce0#64) + 0x920#64) ∗
          ptsToU64 ((rb0.sp - 0xce0#64) + 0x920#64) .full curPtr ∗
          ptsToU64 ((rb0.sp - 0xce0#64) + 0x928#64) .full (BitVec.ofNat 64 (tagByte :: afterTag).length)) ⊢
        CliProstBufCursorOwn ((rb0.sp - 0xce0#64) + 0xbe8#64) ((rb0.sp - 0xce0#64) + 0x920#64) curPtr (tagByte :: afterTag) := by
      unfold CliProstBufCursorOwn
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left ⟨hbpp, hsl, hcur_bd⟩ Entails.rfl
    sep_rw [hpack_c]
    exact Reaches.mono_pre (by sep_frame)
      (mdp_step_tag_from_20f4 m pops a tagByte tagVal wireVal idx targetLocalOff
        prevBuf curPtr dq afterTag rem pa sa rb0 r54 Frame post
        hsp0 hf_le hrem htag_lt htag_ze hwire_eq hwire_lt hfn_nz hidx_eq hidx_le hjt_pc
        hlen62 hp72 hs72 hpl hctx hwire hslow (mdpMergeSavedRegs_upd r54 hs) hk)

end BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2a
