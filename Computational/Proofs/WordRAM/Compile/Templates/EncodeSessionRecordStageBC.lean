/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesRecOut
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Stage (b) (clamped `SessionRecord` wire emitter) and Stage (c) (`EpochGhost` trailer & blob close)

Untrusted. Implements `stageBCCode dst o` (`≤ 3086` instructions, zero wide bits at `15 ≤ N`,
`dst ≤ N`, `o + stageBCCodeLen ≤ N`):

1. `StageBCPre`: post-Stage-(a) machine state (`RecOutSt` opened at `hp1`, `RcTableAt` in
   `[hp0 + 16, hp1)`, and precomputed metadata in scratch slots `hp1 + 1 .. 15`).
2. `stageBCode o`: emits `0x0a :: leb (totLen % 2^64) ++ sessWireBody` into `RecOutSt` at `hp1`
   using compact zero-wide-bit emitters and `RcTableAt` lengths, positioning `(xA, xS)` at
   `BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs`.
3. `stageCCode dst o`: closes `BitCodec.encode bs.bytes` with `[false]`, copies
   `BitCodec.encode g.epoch` and lockstep `(senderRatchetKey, chainEpoch)` pairs via a shared
   `copyNatCode` loop, appends trailing `[false]`, and closes the `BinState` output blob at
   `hp1 + 16` into `mem[fp + dst]` via `append17FinCode dst`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageBC

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords natToBits instBitCodecList)
open _root_.ReductionDsl (bits partyToBool hdrT hdrOfV e2eRecordExtras e2eEncodeSessionRecord
  ghostStIo binStIo)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.E2E (Bytes BinState EpochGhost encodeRecordUnderExtras
  binStateOfUnderExtras ofU8)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some InR)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc condHolds spec_branch)
open Computational.Proofs.WordRAM.RamLib.Control (jumpAfter)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_straight det_seq
  det_vac det_ite_true det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal unpackWords_eq_iff_sb)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 Keep)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_length encode_eq_fl wordsFor_eq)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length div_lt_wordsFor
  wordsFor_le_self)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length fits_64)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap)
open Computational.Proofs.WordRAM.DslBitCodecProofs (natToBits_length_le encode_nat_length_le)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord (leb lebLen leb_lt128
  lebLen_u32 lebLen_u64 lebLen_mod64 sext32 sext32_lt u32Fld u32FldLen i32Fld i32FldLen lenFld
  bytesFld u32Fld_length i32Fld_length lenFld_length sRem recCapBytes recOut_bits_le
  AppendSt17 appendSt17_goto appendSt17_regOnly RecOutSt recOutSt_goto recOutSt_regOnly
  recOutSt_of_scr_keep KeepScr1 KeepScrAll
  ldScr stScr constByte const32 const256 append17FinCode emitFalse17Code emitTrue17Code
  constByte_length
  rdKCode lebLenCode u32FldLenCode i32FldLenCode
  emitCRaw32 emitCFramedBytes emitCPad copyRaw256Code copyNatCode
  append17Fin_det emitBool17_det rdK_det lebLen_det u32FldLen_det i32FldLen_det
  sp_wrCode sp_rdCode sp_lebLen)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordEmit (ldScr_det stScr_det
  constByte_det emitCRaw32_det emitCFramedBytes_det emitCPad_det copyRaw256_det copyNat_det
  flatMap_enc8_length encode_pk_eq encode_idKey_eq encode_privKey_eq encode_bv256_keyToBytes32
  keyToBytes32_length encode_e2eEncodeSessionRecord_eq)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan (SliceAt
  rdBit_of_slice rd32_of_slice encode_pk_len encode_idKey_len encode_privKey_len
  encode_ghostState_eq encode_opt_none encode_opt_some encode_senderChain_eq encode_chainKey_eq
  encode_receiverChain_eq encode_messageKey_eq encode_list_nil encode_list_cons
  mkWireBody rcWireBody MkTableAt tblSize tblSize_le_ghostStIo RcTableAt
  sessWireBody lenFld_sessWireBody_eq
  rdBitCode scan1BytesCode loadPackBytes emitCPack emitCTagDynLen emitCTagVar emitCU32C emitCI32C
  emitCLenHdr sp_rdBit
  rdBit_det scan1Bytes_det emitCPack_det emitCTagDynLen_det emitCTagVar_det emitCU32C_det
  emitCI32C_det emitCLenHdr_det)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
  (detLoopDone detLoopStep blkSplit blkSplitEq loopParts detSeqEx detLiftEx detMonoEx detParamWit)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte
  (iteArms iteTrue iteFalse)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesRecOut
  (recCoreRegs recOutSt_of_mem_regs recOutSt_of_upd_scr keepScr1_refl keepScr1_trans
   keepScr1_of_mem_eq recConst_det recLdScr_det recLdScrConst_det recStScr_det recConstStScr_det
   recIncScr3_det recAdvXS_det recIteT recIteF recScrIteT recScrIteF)

/-! ## 1. Loop / branch combinators, scratch invariants, and `StageBCPre` -/

section CombinatorsAndState

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem det_loop_done {o lb : Nat} (cnd : RAMCond numRegs) (Pre : RAMCfg numRegs → Prop)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hInv : ∀ c pc', Pre c → Pre (goto c pc'))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = true) :
    ∃ g, DetB (spec := spec) w M p o (lb + 2) Pre g (fun _ c' => Pre c') 1 :=
  detLoopDone cnd Pre hbr hInv hcnd

theorem det_loop_step {o oB lb t1 t2 : Nat} (cnd : RAMCond numRegs)
    (Pre Mid Post : RAMCfg numRegs → Prop) {g1 g2 : RAMCfg numRegs → RAMCfg numRegs}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o))
    (hPre : ∀ c pc', Pre c → Pre (goto c pc'))
    (hMid : ∀ c pc', Mid c → Mid (goto c pc'))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hBody : DetB (spec := spec) w M p oB lb Pre g1 (fun _ c1 => Mid c1) t1)
    (hRest : DetB (spec := spec) w M p o (lb + 2) Mid g2 (fun _ c2 => Post c2) t2)
    (hoB : o + 1 = oB := by omega) :
    ∃ g, DetB (spec := spec) w M p o (lb + 2) Pre g (fun _ c2 => Post c2) (t1 + 2 + t2) := by
  subst hoB; exact detLoopStep cnd Pre Mid Post hbr hj hPre hMid hcnd hBody hRest

theorem blockAt_split (o2 : Nat) {o : Nat} {a b full : List (RAMInstr numRegs)}
    (h : BlockAt p o full) (heq : full = a ++ b) (ho : o + a.length = o2 := by simp; try omega) :
    BlockAt p o a ∧ BlockAt p o2 b :=
  blkSplitEq o2 h heq ho

theorem loop_parts (lb : Nat) {cnd : RAMCond numRegs} {body : List (RAMInstr numRegs)} {oL : Nat}
    (hb : BlockAt p oL (.branch cnd (oL + lb + 2) :: (body ++ [.jump oL])))
    (hlb : body.length = lb := by simp) :
    p[oL]? = some (.branch cnd (oL + lb + 2)) ∧
    BlockAt p (oL + 1) body ∧
    p[oL + 1 + lb]? = some (.jump oL) :=
  loopParts lb hb hlb

theorem ite_arms (oE oT : Nat) {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o : Nat}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hoE : o + 1 = oE := by omega) (hoT : o + e.length + 2 = oT := by simp; try omega) :
    BlockAt p oE e ∧ BlockAt p oT t :=
  iteArms oE oT hb hoE hoT

theorem ite_true_det' (le lt : Nat) {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {o oT : Nat} (hb : BlockAt p o (iteCode cnd e t o)) {Pre PreT Post : RAMCfg numRegs → Prop}
    {gT : RAMCfg numRegs → RAMCfg numRegs} {tT : Nat}
    (hT : DetB (spec := spec) w M p oT lt PreT gT (fun _ c' => Post c') tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c oT))
    (hle : e.length = le := by simp) (hlt : t.length = lt := by simp)
    (hoT : o + le + 2 = oT := by omega) :
    ∃ g, DetB (spec := spec) w M p o (le + 2 + lt) Pre g (fun _ c' => Post c') (tT + 2) :=
  iteTrue hb ⟨gT, hT⟩ hc (by simpa [hle, hoT] using hPT) (by omega) hlt (by omega)

theorem ite_false_det' (le lt : Nat) {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {o oE : Nat} (hb : BlockAt p o (iteCode cnd e t o)) {Pre PreE Post : RAMCfg numRegs → Prop}
    {gE : RAMCfg numRegs → RAMCfg numRegs} {tE : Nat}
    (hE : DetB (spec := spec) w M p oE le PreE gE (fun _ c' => Post c') tE)
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c oE))
    (hle : e.length = le := by simp) (hlt : t.length = lt := by simp)
    (hoE : o + 1 = oE := by omega) :
    ∃ g, DetB (spec := spec) w M p o (le + 2 + lt) Pre g (fun _ c' => Post c') (tE + 2) :=
  iteFalse hb hPost ⟨gE, hE⟩ hc (by simpa [hoE] using hPE) hoE hle (by omega)

/-- Preservation of immutable Stage-(b) scratch slots (`k ∈ [1, 16) \ {2, 3, 6}`). -/
@[expose] def KeepCore (hp : Nat) (c c' : RAMCfg numRegs) : Prop :=
  ∀ k, 1 ≤ k → k < 16 → k ≠ 2 → k ≠ 3 → k ≠ 6 → c'.data.mem (hp + k) = c.data.mem (hp + k)

theorem KeepCore.refl (hp : Nat) (c : RAMCfg numRegs) : KeepCore hp c c :=
  fun _ _ _ _ _ _ => rfl

theorem KeepCore.trans {hp : Nat} {c1 c2 c3 : RAMCfg numRegs}
    (h12 : KeepCore hp c1 c2) (h23 : KeepCore hp c2 c3) : KeepCore hp c1 c3 :=
  fun k hk1 hk16 h2 h3 h6 => (h23 k hk1 hk16 h2 h3 h6).trans (h12 k hk1 hk16 h2 h3 h6)

theorem KeepCore.of_keepScr1 {hp : Nat} {c c' : RAMCfg numRegs} (h : KeepScr1 hp c c') :
    KeepCore hp c c' :=
  fun k hk1 hk16 _ _ _ => h k hk1 hk16

/-- Preservation of scratch slots `k ∈ [1, 16) \ {2}` (used by `skCk*`). -/
@[expose] def KeepNo2 (hp : Nat) (c c' : RAMCfg numRegs) : Prop :=
  ∀ k, 1 ≤ k → k < 16 → k ≠ 2 → c'.data.mem (hp + k) = c.data.mem (hp + k)

theorem KeepNo2.refl (hp : Nat) (c : RAMCfg numRegs) : KeepNo2 hp c c :=
  fun _ _ _ _ => rfl

theorem KeepNo2.trans {hp : Nat} {c1 c2 c3 : RAMCfg numRegs}
    (h12 : KeepNo2 hp c1 c2) (h23 : KeepNo2 hp c2 c3) : KeepNo2 hp c1 c3 :=
  fun k hk1 hk16 h2 => (h23 k hk1 hk16 h2).trans (h12 k hk1 hk16 h2)

theorem KeepNo2.of_keepScr1 {hp : Nat} {c c' : RAMCfg numRegs} (h : KeepScr1 hp c c') :
    KeepNo2 hp c c' :=
  fun k hk1 hk16 _ => h k hk1 hk16

theorem KeepNo2.toKeepCore {hp : Nat} {c c' : RAMCfg numRegs} (h : KeepNo2 hp c c') :
    KeepCore hp c c' :=
  fun k hk1 hk16 h2 _ _ => h k hk1 hk16 h2

/-- Preservation of scratch slots `k ∈ [1, 16) \ {2, 6}` (used by `mkEmit*`). -/
@[expose] def KeepNo26 (hp : Nat) (c c' : RAMCfg numRegs) : Prop :=
  ∀ k, 1 ≤ k → k < 16 → k ≠ 2 → k ≠ 6 → c'.data.mem (hp + k) = c.data.mem (hp + k)

theorem KeepNo26.refl (hp : Nat) (c : RAMCfg numRegs) : KeepNo26 hp c c :=
  fun _ _ _ _ _ => rfl

theorem KeepNo26.trans {hp : Nat} {c1 c2 c3 : RAMCfg numRegs}
    (h12 : KeepNo26 hp c1 c2) (h23 : KeepNo26 hp c2 c3) : KeepNo26 hp c1 c3 :=
  fun k hk1 hk16 h2 h6 => (h23 k hk1 hk16 h2 h6).trans (h12 k hk1 hk16 h2 h6)

theorem KeepNo26.of_keepScr1 {hp : Nat} {c c' : RAMCfg numRegs} (h : KeepScr1 hp c c') :
    KeepNo26 hp c c' :=
  fun k hk1 hk16 _ _ => h k hk1 hk16

theorem KeepNo26.toKeepCore {hp : Nat} {c c' : RAMCfg numRegs} (h : KeepNo26 hp c c') :
    KeepCore hp c c' :=
  fun k hk1 hk16 h2 _ h6 => h k hk1 hk16 h2 h6

/-- Preservation of scratch slots `k ∈ [1, 16) \ {3}` (used by `b4EkLoop`). -/
@[expose] def KeepNo3 (hp : Nat) (c c' : RAMCfg numRegs) : Prop :=
  ∀ k, 1 ≤ k → k < 16 → k ≠ 3 → c'.data.mem (hp + k) = c.data.mem (hp + k)

theorem KeepNo3.refl (hp : Nat) (c : RAMCfg numRegs) : KeepNo3 hp c c :=
  fun _ _ _ _ => rfl

theorem KeepNo3.trans {hp : Nat} {c1 c2 c3 : RAMCfg numRegs}
    (h12 : KeepNo3 hp c1 c2) (h23 : KeepNo3 hp c2 c3) : KeepNo3 hp c1 c3 :=
  fun k hk1 hk16 h3 => (h23 k hk1 hk16 h3).trans (h12 k hk1 hk16 h3)

theorem KeepNo3.of_keepScr1 {hp : Nat} {c c' : RAMCfg numRegs} (h : KeepScr1 hp c c') :
    KeepNo3 hp c c' :=
  fun k hk1 hk16 _ => h k hk1 hk16

theorem KeepNo3.toKeepCore {hp : Nat} {c c' : RAMCfg numRegs} (h : KeepNo3 hp c c') :
    KeepCore hp c c' :=
  fun k hk1 hk16 _ h3 _ => h k hk1 hk16 h3

/-- Entry state for `stageBCCode` (matches `Stage0APost` field-for-field). -/
structure StageBCPre (w fp hp0 hp1 : Nat) (m0 : Nat → Nat) (q0 a_g totLen : Nat)
    (isB : Bool) (pEk pKem mode remReg locReg spkU : Nat) (opkOpt : Option Nat) (pqspkU : Nat)
    (rcs : List ReceiverChain) (S_rcs : Nat) (c : RAMCfg numRegs) where
  m1 : Nat → Nat
  hRec : RecOutSt w fp hp1 m1 q0 isB [] c
  hxA : c.data.regs xA = a_g
  hxS : c.data.regs xS = 1
  hm0 : ∀ x, x < hp0 → m1 x = m0 x
  hRcTbl : RcTableAt m1 (hp0 + 16) S_rcs rcs
  s1 : c.data.mem (hp1 + 1) = a_g
  s2 : c.data.mem (hp1 + 2) = isB.toNat
  s3 : c.data.mem (hp1 + 3) = totLen
  s4 : c.data.mem (hp1 + 4) = pEk
  s5 : c.data.mem (hp1 + 5) = pKem
  s6 : c.data.mem (hp1 + 6) = hp0 + 16
  s7 : c.data.mem (hp1 + 7) = hp0 + 16
  s8 : c.data.mem (hp1 + 8) = mode
  s9 : c.data.mem (hp1 + 9) = remReg
  s10 : c.data.mem (hp1 + 10) = locReg
  s11 : c.data.mem (hp1 + 11) = spkU
  s12 : c.data.mem (hp1 + 12) = (if opkOpt.isSome then 1 else 0)
  s13 : c.data.mem (hp1 + 13) = opkOpt.getD 0
  s14 : c.data.mem (hp1 + 14) = pqspkU
  s15 : c.data.mem (hp1 + 15) = rcs.length

/-- Lockstep extraction of `senderRatchetKey` slices along `RcTableAt` for Stage (c). -/
@[expose] def SrkTableAt (w : Nat) (m : Nat → Nat) (a hp : Nat) :
    Nat → List PublicKey → Prop
  | _, [] => True
  | q, srk :: srks =>
    q + 2 < hp ∧
    SliceAt w m a hp (m (q + 1)) (BitCodec.encode srk) ∧
    SrkTableAt w m a hp (m (q + 2)) srks

theorem srkTableAt_of_rcTableAt {w a hp0 hp1 : Nat} {m0 m1 : Nat → Nat}
    (hm0 : ∀ x, x < hp0 → m1 x = m0 x) :
    ∀ (q S : Nat) (rcs : List ReceiverChain) (tail : List Bool),
      q + tblSize rcs ≤ hp1 →
      hp0 ≤ hp1 →
      RcTableAt m1 q S rcs →
      SliceAt w m0 a hp0 S (BitCodec.encode rcs ++ tail) →
      SrkTableAt w m1 a hp1 q (rcs.map (·.senderRatchetKey))
  | _, _, [], _, _, _, _, _ => trivial
  | q, S, rc :: rcs, tail, hq_le, h01, ⟨_, hS1, hq2, _, hrest⟩, hsl => by
    rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl
    have hsl1 := hsl.right
    simp only [List.length_singleton] at hsl1
    have hsl_rc := hsl1.left
    have hsl_rcs := hsl1.right
    rw [encode_receiverChain_eq] at hsl_rc
    have hsl_srk : SliceAt w m1 a hp1 (S + 1) (BitCodec.encode rc.senderRatchetKey) :=
      (hsl_rc.left.ext_mem hm0).mono_hp h01
    simp only [tblSize] at hq_le
    refine ⟨by omega, by rwa [hS1], ?_⟩
    rw [hq2]
    exact srkTableAt_of_rcTableAt hm0 (q + 3 + 2 * rc.messageKeys.length)
      (S + 1 + (BitCodec.encode rc).length) rcs tail (by omega) h01 hrest hsl_rcs

end CombinatorsAndState

/-! ## 2. Code definitions (`stageBCode`, `stageCCode`, `stageBCCode`) and exact lengths -/

section CodeDefs

/-- Emit 2-byte static header `[b1, b2]` via `emitCPack` + 32 raw bytes from `(s1, xS)` (`119` instrs). -/
@[expose] def emitPack2Raw32Code (b1 b2 : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  emitCPack [b1, b2] o ++ (ldScr 1 xA ++ emitCRaw32 (o + 54))

/-- Emit 3-byte static header `[b1, b2, b3]` via `emitCPack` + 32 raw bytes from `(s1, xS)` (`127` instrs). -/
@[expose] def emitPack3Raw32Code (b1 b2 b3 : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  emitCPack [b1, b2, b3] o ++ (ldScr 1 xA ++ emitCRaw32 (o + 62))

/-- Read 32-bit `u32` at `(xA, xS)`, advance `xS += 32`, emit `u32Fld tag`, restore `xA := s1` (`92` instrs). -/
@[expose] def emitReadU32FldCode (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  rdKCode 4 8 ++
    (const32 u5 ++ ([.bin .add xS xS u5, .copy xA u3] ++
      (emitCU32C tag (o + 33) ++ ldScr 1 xA)))

/-- Emit `u32Fld tag mem[hp1 + s]` (`59` instructions). -/
@[expose] def emitScrU32FldCode (s : Nat) (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  ldScr s xA ++ emitCU32C tag (o + 3)

/-- Peek 32-bit `ck.index` at `(xA, xS + 256)` into `s2` and `xA`, restoring `xS` (`38` instrs). -/
@[expose] def peekCkIdxCode : List (RAMInstr numRegs) :=
  [.copy xE xS] ++
    (const256 u5 ++ ([.bin .add xS xS u5] ++
      (rdKCode 4 8 ++ ([.copy xS xE] ++ (stScr 2 u3 ++ [.copy xA u3])))))

/-- Emit `[0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++ u32Fld 0x08#8 ck.index.toNat`
from `(s1, xS)` and set `s2 := 2`, preserving `xS` (`169` instructions). -/
@[expose] def emitChainKeyHdr (oH : Nat) : List (RAMInstr numRegs) :=
  peekCkIdxCode ++
    (u32FldLenCode (oH + 38) ++
      (emitCTagDynLen 0x1a#8 34 (oH + 54) ++
        (emitScrU32FldCode 2 0x08#8 (oH + 106) ++
          ([.const u1 2] ++ stScr 2 u1))))

/-- Shared `sk`/`ck` sub-loop body (`310` instructions):
* `s2 = 0`: sets `s2 := 1` and emits `[0x12, 0x20] ++ sk32` (`xS += 256`);
* `s2 = 1`: emits `ChainKey` index header, sets `s2 := 2`, emits `[0x12, 0x20] ++ ckKey32`,
  and advances `xS += 288`. -/
@[expose] def skCkBody (oK : Nat) : List (RAMInstr numRegs) :=
  ldScr 2 u1 ++ [.const u4 0] ++
    iteCode (.eq u1 u4)
      (emitChainKeyHdr (oK + 5))
      ([.const u1 1] ++ stScr 2 u1)
      (oK + 4) ++
    emitPack2Raw32Code 0x12#8 0x20#8 (oK + 179) ++
    (ldScr 2 u1 ++ [.const u4 1, .bin .sub u2 u1 u4] ++
      (const32 u5 ++ [.bin .mul u5 u5 u2, .bin .add xS xS u5, .const u4 2]))

@[expose] def skCkLoop (oS : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u1 u4) (oS + 310 + 2) :: (skCkBody (oS + 1) ++ [.jump oS])

@[expose] def skCkSetup (oP : Nat) : List (RAMInstr numRegs) :=
  ldScr 3 u2 ++ [.const u4 1] ++
    iteCode (.eq u2 u4)
      (rdBitCode ++ [.const u5 1, .bin .add xS xS u5, .const u1 2, .bin .sub u1 u1 u3])
      [.const u1 0]
      (oP + 4) ++
    (stScr 2 u1 ++ [.const u4 2])

/-- Stage B0: outer `0x0a :: leb (totLen % 2^64)` record header (`68` instructions). -/
@[expose] def segB0Code (o : Nat) : List (RAMInstr numRegs) :=
  ldScr 3 xA ++ (emitCLenHdr 0x0a#8 (o + 3) ++ ldScr 1 xA)

/-- Stage B1: Fields 1–5 (`sessionVersion`, `localIdentity`, `remoteIdentity`, `rootKey`,
`previousCounter`) via a 3-step loop sharing one `emitCRaw32` (`472` instructions). -/
@[expose] def b1KeyStepBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr 3 u1 ++ [.const u4 0] ++
    iteCode (.eq u1 u4)
      (ldScr 3 u1 ++ [.const u4 1] ++
        iteCode (.eq u1 u4)
          (emitCPack [0x22#8, 0x20#8] (oB + 10) ++ [.const u3 1])
          (rdBitCode ++ [.const u5 1, .bin .add xS xS u5] ++
            iteCode (.eq u3 u4)
              (emitCPack [0x1a#8, 0x21#8, 0x05#8] (oB + 75) ++ [.const u3 1])
              [.const u3 0]
              (oB + 74))
          (oB + 9))
      (emitCPack [0x12#8, 0x21#8, 0x05#8] (oB + 138) ++ [.const u3 1])
      (oB + 4) ++
    [.const u4 0] ++
    iteCode (.eq u3 u4) (ldScr 1 xA ++ emitCRaw32 (oB + 203)) [] (oB + 199) ++
    ldScr 3 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 3 u1 ++
    [.const u4 3]

@[expose] def b1KeyStepLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u1 u4) (oL + 278 + 2) :: (b1KeyStepBody (oL + 1) ++ [.jump oL])

@[expose] def segB1Code (o : Nat) : List (RAMInstr numRegs) :=
  emitReadU32FldCode 0x08#8 o ++
    ([.const u1 0] ++ stScr 3 u1 ++ [.const u4 3] ++
      b1KeyStepLoop (o + 97) ++
      (ldScr 1 xA ++ emitReadU32FldCode 0x28#8 (o + 380)))

/-- Per-`mk` emitter inside `ReceiverChain` (`332` instructions; uses `s2` for `S_seed`, bumps `s6` by 2). -/
@[expose] def mkSeedArm (oS : Nat) : List (RAMInstr numRegs) :=
  emitCLenHdr 0x2a#8 oS ++
    (ldScr 6 u1 ++ ([.const u5 1, .bin .add u1 u1 u5, .load xF u1] ++
      (ldScr 1 xA ++ (ldScr 2 xS ++ emitCFramedBytes (oS + 74)))))

@[expose] def mkEmitBody (oB : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xS xS u5] ++
    (stScr 2 xS ++ (ldScr 6 u1 ++ [.load xA u1])) ++
    emitCLenHdr 0x22#8 (oB + 9) ++
    (ldScr 6 u1 ++
      ([.const u5 1, .bin .add u1 u1 u5, .load u2 u1,
        .const u4 9, .bin .mul u2 u2 u4, .bin .add u2 u2 u5, .bin .add xS xS u2] ++
        (ldScr 1 xA ++ (rdKCode 4 8 ++ [.copy xA u3])))) ++
    emitCU32C 0x08#8 (oB + 112) ++
    (ldScr 6 u1 ++ [.const u5 1, .bin .add u1 u1 u5, .load xA u1, .const u1 0]) ++
    iteCode (.eq xA u1) (mkSeedArm (oB + 176)) [] (oB + 175) ++
    (ldScr 2 xS ++
      (ldScr 6 u1 ++
        ([.const u5 1, .bin .add u2 u1 u5, .load u2 u2, .const u5 2, .bin .add u1 u1 u5] ++
          (stScr 6 u1 ++
            ([.const u4 9, .bin .mul u2 u2 u4] ++
              (constByte u3 33#8 ++
                ([.bin .add u2 u2 u3, .bin .add xS xS u2] ++
                  (ldScr 1 xA ++ rdBitCode))))))))

@[expose] def mkEmitLoop (oM : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oM + 332 + 2) :: (mkEmitBody (oM + 1) ++ [.jump oM])

/-- Unified `Chain` emitter for Field 6 (`SenderChain`, `s3 = 1`) and Field 7 (`ReceiverChain`s,
`s3 = 0`) (`1056` instructions). -/
@[expose] def peekScIdxCode : List (RAMInstr numRegs) :=
  [.copy xE xS] ++
    (const256 u5 ++ ([.const u2 3, .bin .mul u5 u5 u2, .bin .add xS xS u5] ++
      (rdKCode 4 8 ++ [.copy xS xE, .copy xA u3])))

@[expose] def chainHdrSender (oS : Nat) : List (RAMInstr numRegs) :=
  peekScIdxCode ++ (u32FldLenCode (oS + 37) ++ emitCTagDynLen 0x32#8 105 (oS + 53))

@[expose] def chainHdrRecv (oR : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xS xS u5] ++
    (ldScr 6 u1 ++ ([.load xA u1, .const u4 3, .bin .add u1 u1 u4] ++ stScr 6 u1)) ++
    emitCLenHdr 0x3a#8 (oR + 11)

@[expose] def chainLoopBody (oC : Nat) : List (RAMInstr numRegs) :=
  ldScr 3 u2 ++ [.const u4 1] ++
    iteCode (.eq u2 u4) (chainHdrRecv (oC + 5)) (chainHdrSender (oC + 79)) (oC + 4) ++
    emitPack3Raw32Code 0x0a#8 0x21#8 0x05#8 (oC + 184) ++
    skCkSetup (oC + 311) ++
    skCkLoop (oC + 335) ++
    (ldScr 3 u2 ++ [.const u4 1] ++
      iteCode (.eq u2 u4)
        (rdBitCode ++ mkEmitLoop (oC + 661) ++ [.const u5 1, .bin .add xS xS u5] ++ rdBitCode)
        ([.const u1 0] ++ stScr 3 u1 ++ rdBitCode)
        (oC + 651))

@[expose] def chainLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oL + 1020 + 2) :: (chainLoopBody (oL + 1) ++ [.jump oL])

@[expose] def segB23Code (o : Nat) : List (RAMInstr numRegs) :=
  rdBitCode ++ [.const u5 1, .bin .add xS xS u5] ++
    iteCode (.eq u3 u4)
      ([.const u1 1] ++ stScr 3 u1 ++ [.const u3 1, .const u4 0])
      ([.const u1 0] ++ stScr 3 u1 ++ rdBitCode)
      (o + 11) ++
    chainLoop (o + 32) ++
    [.const u5 1, .bin .add xS xS u5]

/-- Stage B4: Fields 9, 10, 11, 13, 14, 15 (`1065` instructions; shares `[tag, 0x21, 0x05] ++ ek32`
between Field 9 and Field 13 via a 2-step `s3 ∈ {0, 1}` loop). -/
@[expose] def pendLenAlice (oL : Nat) : List (RAMInstr numRegs) :=
  ldScr 12 u2 ++ [.const u4 0] ++
    iteCode (.eq u2 u4)
      (ldScr 13 xA ++ lebLenCode (oL + 8) ++ [.const u4 1, .bin .add xF u3 u4])
      [.const xF 0]
      (oL + 4) ++
    (ldScr 11 xA ++ i32FldLenCode (oL + 25) ++ [.bin .add u3 xF u3])

@[expose] def pendPreArm (oP : Nat) : List (RAMInstr numRegs) :=
  ldScr 8 u2 ++ [.const u4 2] ++
    iteCode (.eq u2 u4) [.const u3 0] (pendLenAlice (oP + 7)) (oP + 4) ++
    emitCTagDynLen 0x4a#8 35 (oP + 60) ++
    (ldScr 8 u1 ++ ldScr 12 u2 ++
      [.const u4 1, .bin .sub u1 u1 u4, .bin .mul u2 u1 u2, .const u4 0]) ++
    iteCode (.eq u2 u4) (ldScr 13 xA ++ emitCTagVar 0x08#8 (oP + 126)) [] (oP + 122)

@[expose] def b4EkLoopBody (oE : Nat) : List (RAMInstr numRegs) :=
  ldScr 3 u1 ++ [.const u4 0] ++
    iteCode (.eq u1 u4)
      (emitCPack [0x6a#8, 0x21#8, 0x05#8] (oE + 5) ++ [.const u3 1])
      (ldScr 8 u2 ++ [.const u4 0] ++
        iteCode (.eq u2 u4)
          (pendPreArm (oE + 71) ++ emitCPack [0x12#8, 0x21#8, 0x05#8] (oE + 251) ++ [.const u3 1])
          [.const u3 0]
          (oE + 70))
      (oE + 4) ++
    [.const u4 0] ++
    iteCode (.eq u3 u4) (ldScr 4 u1 ++ emitCPad 4 8 (oE + 318)) [] (oE + 314) ++
    (ldScr 3 u1 ++ [.const u4 0] ++
      iteCode (.eq u1 u4)
        []
        ((ldScr 8 u2 ++ [.const u4 2] ++
            iteCode (.eq u2 u4) [] (ldScr 11 xA ++ emitCI32C 0x18#8 (oE + 401)) (oE + 396)) ++
          emitScrU32FldCode 9 0x50#8 (oE + 468) ++
          emitScrU32FldCode 10 0x58#8 (oE + 527))
        (oE + 390)) ++
    (ldScr 3 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 3 u1 ++ [.const u4 2])

@[expose] def b4EkLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u1 u4) (oL + 595 + 2) :: (b4EkLoopBody (oL + 1) ++ [.jump oL])

@[expose] def kybEmitArm (oA : Nat) : List (RAMInstr numRegs) :=
  ldScr 14 xA ++ u32FldLenCode (oA + 3) ++
    constByte xA 98#8 ++
    [.const u5 4, .bin .shiftLeft xA xA u5, .bin .add xA xA u5, .bin .add xA xA u3] ++
    emitCLenHdr 0x72#8 (oA + 28) ++
    emitScrU32FldCode 14 0x08#8 (oA + 90) ++
    emitCPack [0x12#8, 0xa1#8, 0x0c#8, 0x08#8] (oA + 149) ++
    (ldScr 5 u1 ++ emitCPad 32 49 (oA + 219))

@[expose] def b4Field14Code (oK : Nat) : List (RAMInstr numRegs) :=
  ldScr 8 u2 ++ [.const u4 2] ++
    iteCode (.eq u2 u4) [] (kybEmitArm (oK + 6)) (oK + 4)

@[expose] def b4Field15Code (oP : Nat) : List (RAMInstr numRegs) :=
  ldScr 1 xA ++ ldScr 2 xS ++ scan1BytesCode (oP + 6) ++
    stScr 3 xS ++ stScr 6 xE ++ [.copy xA xE, .const u1 0] ++
    iteCode (.eq xA u1)
      (emitCLenHdr 0x7a#8 (oP + 42) ++
        ldScr 1 xA ++ ldScr 2 xS ++ ldScr 6 xF ++ emitCFramedBytes (oP + 113))
      []
      (oP + 41) ++
    (ldScr 1 xA ++ ldScr 3 xS)

@[expose] def segB4Code (o : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xS xS u5] ++ stScr 2 xS ++
    ([.const u1 0] ++ stScr 3 u1 ++ [.const u4 2]) ++
    b4EkLoop (o + 10) ++
    b4Field14Code (o + 607) ++
    b4Field15Code (o + 899)

/-- Full Stage (b) code (`2661` instructions). -/
@[expose] def stageBCode (o : Nat) : List (RAMInstr numRegs) :=
  segB0Code o ++
    segB1Code (o + 68) ++
    segB23Code (o + 540) ++
    segB4Code (o + 1596)

/-- Stage (c) zip probe (`17` instructions): `u3 := (remRcs > 0 && cesTag == 1) ? 1 : 0`, `u4 := 0`. -/
@[expose] def zipProbeCode : List (RAMInstr numRegs) :=
  rdBitCode ++
    ldScr 15 u1 ++
    [.const u2 1, .bin .sub u1 u2 u1, .bin .sub u1 u2 u1, .bin .mul u3 u1 u3, .const u4 0]

/-- Stage (c) non-initial step prefix (`103` instructions):
saves `xS + 1` in `s2`, decrements `s15`, emits `true`, loads `srk` offset from `s7` & advances
`s7`, copies 256 bits of `srk`, and restores `xS` from `s2`. -/
@[expose] def zipSrkStep (oZ : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add u1 xS u5] ++ stScr 2 u1 ++
    ldScr 15 u1 ++ [.const u5 1, .bin .sub u1 u1 u5] ++ stScr 15 u1 ++
    emitTrue17Code ++
    ldScr 7 u1 ++
    [.const u5 1, .bin .add u2 u1 u5, .load xS u2,
     .const u5 2, .bin .add u2 u1 u5, .load u2 u2] ++
    stScr 7 u2 ++
    copyRaw256Code (oZ + 42) ++
    ldScr 2 xS

@[expose] def stageCLoopBody (oB : Nat) : List (RAMInstr numRegs) :=
  ldScr 3 u1 ++ [.const u4 1] ++
    iteCode (.eq u1 u4)
      (zipSrkStep (oB + 5))
      ([.const u1 0] ++ stScr 3 u1)
      (oB + 4) ++
    copyNatCode (oB + 113) ++
    zipProbeCode

@[expose] def stageCLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oL + 317 + 2) :: (stageCLoopBody (oL + 1) ++ [.jump oL])

/-- Full Stage (c) code (`375` instructions): `[false]` + shared `epoch`/`chainEpochs` loop +
`[false]` + `append17FinCode dst`. -/
@[expose] def stageCCode (dst o : Nat) : List (RAMInstr numRegs) :=
  emitFalse17Code ++
    ([.const u1 1] ++ stScr 3 u1 ++ [.const u3 1, .const u4 0]) ++
    stageCLoop (o + 23) ++
    emitFalse17Code ++
    append17FinCode dst

/-- Combined Stage (b) + Stage (c) code (`3036 ≤ 3086` instructions). -/
@[expose] def stageBCCode (dst o : Nat) : List (RAMInstr numRegs) :=
  stageBCode o ++ stageCCode dst (o + 2661)

@[simp] theorem emitCPack2_length (b1 b2 : BitVec 8) (o : Nat) :
    (emitCPack [b1, b2] o).length = 51 := by
  simp [emitCPack, loadPackBytes]
@[simp] theorem emitCPack3_length (b1 b2 b3 : BitVec 8) (o : Nat) :
    (emitCPack [b1, b2, b3] o).length = 59 := by
  simp [emitCPack, loadPackBytes]
@[simp] theorem emitCPack4_length (b1 b2 b3 b4 : BitVec 8) (o : Nat) :
    (emitCPack [b1, b2, b3, b4] o).length = 67 := by
  simp [emitCPack, loadPackBytes]
@[simp] theorem emitPack2Raw32Code_length (b1 b2 : BitVec 8) (o : Nat) :
    (emitPack2Raw32Code b1 b2 o).length = 119 := by simp [emitPack2Raw32Code]
@[simp] theorem emitPack3Raw32Code_length (b1 b2 b3 : BitVec 8) (o : Nat) :
    (emitPack3Raw32Code b1 b2 b3 o).length = 127 := by simp [emitPack3Raw32Code]
@[simp] theorem emitReadU32FldCode_length (tag : BitVec 8) (o : Nat) :
    (emitReadU32FldCode tag o).length = 92 := by simp [emitReadU32FldCode]
@[simp] theorem emitScrU32FldCode_length (s : Nat) (tag : BitVec 8) (o : Nat) :
    (emitScrU32FldCode s tag o).length = 59 := by simp [emitScrU32FldCode]
@[simp] theorem peekCkIdxCode_length : peekCkIdxCode.length = 38 := by simp [peekCkIdxCode]
@[simp] theorem emitChainKeyHdr_length (oH : Nat) :
    (emitChainKeyHdr oH).length = 169 := by simp [emitChainKeyHdr]
@[simp] theorem skCkBody_length (oK : Nat) : (skCkBody oK).length = 310 := by simp [skCkBody]
@[simp] theorem skCkLoop_length (oS : Nat) : (skCkLoop oS).length = 312 := by simp [skCkLoop]
@[simp] theorem skCkSetup_length (oP : Nat) : (skCkSetup oP).length = 24 := by simp [skCkSetup]
@[simp] theorem segB0Code_length (o : Nat) : (segB0Code o).length = 68 := by simp [segB0Code]
@[simp] theorem b1KeyStepBody_length (oB : Nat) :
    (b1KeyStepBody oB).length = 278 := by simp [b1KeyStepBody]
@[simp] theorem b1KeyStepLoop_length (oL : Nat) :
    (b1KeyStepLoop oL).length = 280 := by simp [b1KeyStepLoop]
@[simp] theorem segB1Code_length (o : Nat) : (segB1Code o).length = 472 := by simp [segB1Code]
@[simp] theorem mkSeedArm_length (oS : Nat) : (mkSeedArm oS).length = 120 := by simp [mkSeedArm]
@[simp] theorem mkEmitBody_length (oB : Nat) : (mkEmitBody oB).length = 332 := by simp [mkEmitBody]
@[simp] theorem mkEmitLoop_length (oM : Nat) : (mkEmitLoop oM).length = 334 := by simp [mkEmitLoop]
@[simp] theorem peekScIdxCode_length : peekScIdxCode.length = 37 := by simp [peekScIdxCode]
@[simp] theorem chainHdrSender_length (oS : Nat) :
    (chainHdrSender oS).length = 105 := by simp [chainHdrSender]
@[simp] theorem chainHdrRecv_length (oR : Nat) :
    (chainHdrRecv oR).length = 73 := by simp [chainHdrRecv]
@[simp] theorem chainLoopBody_length (oC : Nat) :
    (chainLoopBody oC).length = 1020 := by simp [chainLoopBody]
@[simp] theorem chainLoop_length (oL : Nat) :
    (chainLoop oL).length = 1022 := by simp [chainLoop]
@[simp] theorem segB23Code_length (o : Nat) :
    (segB23Code o).length = 1056 := by simp [segB23Code]
@[simp] theorem pendLenAlice_length (oL : Nat) :
    (pendLenAlice oL).length = 53 := by simp [pendLenAlice]
@[simp] theorem pendPreArm_length (oP : Nat) :
    (pendPreArm oP).length = 180 := by simp [pendPreArm]
@[simp] theorem b4EkLoopBody_length (oE : Nat) :
    (b4EkLoopBody oE).length = 595 := by simp [b4EkLoopBody]
@[simp] theorem b4EkLoop_length (oL : Nat) :
    (b4EkLoop oL).length = 597 := by simp [b4EkLoop]
@[simp] theorem kybEmitArm_length (oA : Nat) :
    (kybEmitArm oA).length = 286 := by simp [kybEmitArm]
@[simp] theorem b4Field14Code_length (oK : Nat) :
    (b4Field14Code oK).length = 292 := by simp [b4Field14Code]
@[simp] theorem b4Field15Code_length (oP : Nat) :
    (b4Field15Code oP).length = 166 := by simp [b4Field15Code]
@[simp] theorem segB4Code_length (o : Nat) :
    (segB4Code o).length = 1065 := by simp [segB4Code]
@[simp] theorem stageBCode_length (o : Nat) :
    (stageBCode o).length = 2661 := by simp [stageBCode]
@[simp] theorem zipProbeCode_length : zipProbeCode.length = 17 := by simp [zipProbeCode]
@[simp] theorem zipSrkStep_length (oZ : Nat) :
    (zipSrkStep oZ).length = 103 := by simp [zipSrkStep]
@[simp] theorem stageCLoopBody_length (oB : Nat) :
    (stageCLoopBody oB).length = 317 := by simp [stageCLoopBody]
@[simp] theorem stageCLoop_length (oL : Nat) :
    (stageCLoop oL).length = 319 := by simp [stageCLoop]
@[simp] theorem stageCCode_length (dst o : Nat) :
    (stageCCode dst o).length = 375 := by simp [stageCCode]
@[simp] theorem stageBCCode_length (dst o : Nat) :
    (stageBCCode dst o).length = 3036 := by simp [stageBCCode]

end CodeDefs

/-! ## 3. Zero-wide-bit (`SmallP N`) proofs for `stageBCCode` -/

section SmallPLemmas

set_option linter.unusedSimpArgs false

theorem sp_stageBC {N dst o : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (ho : o + 3036 ≤ N) :
    SmallP N (stageBCCode dst o) := by
  have hB0 : SmallP N (segB0Code o) := by smallP_auto [sp_wrCode, loadPackBytes]
  have hB1 : SmallP N (segB1Code (o + 68)) := by smallP_auto [sp_wrCode, sp_rdBit, loadPackBytes]
  have hB23_ck : SmallP N (skCkLoop (o + 540 + 32 + 1 + 335)) := by
    smallP_auto [sp_wrCode, sp_rdCode, sp_rdBit, sp_lebLen, loadPackBytes]
  have hB23_mk : SmallP N (mkEmitLoop (o + 540 + 32 + 1 + 661)) := by
    smallP_auto [sp_wrCode, sp_rdCode, sp_rdBit, sp_lebLen, loadPackBytes]
  have hB23 : SmallP N (segB23Code (o + 540)) := by
    smallP_auto [sp_wrCode, sp_rdCode, sp_rdBit, sp_lebLen, loadPackBytes, hB23_ck, hB23_mk]
  have hB4_ek : SmallP N (b4EkLoop (o + 1596 + 10)) := by
    smallP_auto [sp_wrCode, sp_rdCode, sp_rdBit, sp_lebLen, loadPackBytes]
  have hB4_14 : SmallP N (b4Field14Code (o + 1596 + 607)) := by
    smallP_auto [sp_wrCode, sp_rdCode, sp_rdBit, sp_lebLen, loadPackBytes]
  have hB4_15 : SmallP N (b4Field15Code (o + 1596 + 899)) := by
    smallP_auto [sp_wrCode, sp_rdCode, sp_rdBit, sp_lebLen, loadPackBytes]
  have hB4 : SmallP N (segB4Code (o + 1596)) := by
    smallP_auto [hB4_ek, hB4_14, hB4_15]
  have hC : SmallP N (stageCCode dst (o + 2661)) := by smallP_auto [sp_wrCode, sp_rdBit, loadPackBytes]
  smallP_auto [hB0, hB1, hB23, hB4, hC]

end SmallPLemmas

/-! ## 4. Stage-(b) deterministic block specifications (`segB0` – `segB3`) -/

section StageBSpecs

set_option linter.unusedSimpArgs false

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

@[expose] def IsCoreReg (i : Fin numRegs) : Prop :=
  i = regFp ∨ i = regHp ∨ i = xW ∨ i = xMask ∨ i = xB ∨ i = xD ∨ i = xP

instance (i : Fin numRegs) : Decidable (IsCoreReg i) := by
  unfold IsCoreReg; infer_instance

theorem IsCoreReg.lt11 {i : Fin numRegs} (h : IsCoreReg i) : i.val < 11 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem det_param' {A : Type} {o len t : Nat} (Pre : RAMCfg numRegs → Prop)
    (φ : RAMCfg numRegs → A) (Pa : A → RAMCfg numRegs → Prop)
    (Q : RAMCfg numRegs → RAMCfg numRegs → Prop)
    (hPa : ∀ c, Pre c → Pa (φ c) c)
    (h : ∀ a, ∃ g, DetB (spec := spec) w M p o len (Pa a) g Q t) :
    ∃ g, DetB (spec := spec) w M p o len Pre g Q t :=
  det_param Pre φ Pa Q hPa fun a =>
    let ⟨g, hg⟩ := h a
    ⟨g, hg.mono' (fun _ hp => hp) (fun _ _ _ hq _ => hq) le_rfl⟩

theorem BlobAt.mono_ext {hb hp0 hp1 pb : Nat} {m0 m1 : Nat → Nat} {bs : List Bool}
    (hw0 : 0 < w) (h : BlobAt w m0 hb hp0 pb bs)
    (hm : ∀ x, x < hp0 → m1 x = m0 x) (hle : hp0 ≤ hp1) :
    BlobAt w m1 hb hp1 pb bs := by
  obtain ⟨h0, h1, h2, hunp⟩ := h
  refine ⟨(hm pb (by omega)).trans h0, h1, by omega, ?_⟩
  rw [unpackWords_eq_iff_sb hw0] at hunp ⊢
  intro i hi
  have hdiv := div_lt_wordsFor hw0 hi
  unfold sb
  rw [hm (pb + 1 + i / w) (by omega)]
  exact hunp i hi

theorem u32FldLen_le_6 {u : Nat} (hu : u < 2 ^ 32) : u32FldLen u ≤ 6 := by
  unfold u32FldLen; split_ifs
  · omega
  · have := lebLen_u32 hu; omega

theorem i32FldLen_le_11 {u : Nat} (hu : u < 2 ^ 32) : i32FldLen u ≤ 11 := by
  unfold i32FldLen; split_ifs
  · omega
  · have := lebLen_u64 (sext32_lt hu); omega

theorem appendSt17_preserve_mem {fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c c' : RAMCfg numRegs} (hA : AppendSt17 w fp hp m0 q0 bs c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hreg : ∀ i : Fin numRegs, IsCoreReg i → c'.data.regs i = c.data.regs i) :
    AppendSt17 w fp hp m0 q0 bs c' := by
  obtain ⟨hq0, hFp, hHp, hW, hM, hB, hD, hP, hlow, hbits, hinv⟩ := hA
  exact ⟨hq.trans hq0,
    (hreg regFp (.inl rfl)).trans hFp,
    (hreg regHp (.inr (.inl rfl))).trans hHp,
    (hreg xW (.inr (.inr (.inl rfl)))).trans hW,
    (hreg xMask (.inr (.inr (.inr (.inl rfl))))).trans hM,
    (hreg xB (.inr (.inr (.inr (.inr (.inl rfl)))))).trans hB,
    (hreg xD (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))).trans hD,
    (hreg xP (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))).trans hP,
    fun x hx => (congrFun hm x).trans (hlow x hx),
    fun i hi => by unfold sb; rw [hm]; exact hbits i hi,
    by rw [hm]; exact hinv⟩

theorem appendSt17_preserve_upd {fp hp s val : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c c' : RAMCfg numRegs} (hA : AppendSt17 w fp hp m0 q0 bs c) (hs15 : s ≤ 15)
    (hq : c'.queries = c.queries)
    (hm : c'.data.mem = Function.update c.data.mem (hp + s) val)
    (hreg : ∀ i : Fin numRegs, IsCoreReg i → c'.data.regs i = c.data.regs i) :
    AppendSt17 w fp hp m0 q0 bs c' := by
  obtain ⟨hq0, hFp, hHp, hW, hM, hB, hD, hP, hlow, hbits, hinv⟩ := hA
  refine ⟨hq.trans hq0,
    (hreg regFp (.inl rfl)).trans hFp,
    (hreg regHp (.inr (.inl rfl))).trans hHp,
    (hreg xW (.inr (.inr (.inl rfl)))).trans hW,
    (hreg xMask (.inr (.inr (.inr (.inl rfl))))).trans hM,
    (hreg xB (.inr (.inr (.inr (.inr (.inl rfl)))))).trans hB,
    (hreg xD (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))).trans hD,
    (hreg xP (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))).trans hP,
    fun x hx => ?_, fun i hi => ?_, ?_⟩
  · rw [hm, Function.update_of_ne (by omega)]; exact hlow x hx
  · unfold sb
    rw [hm, Function.update_of_ne (by generalize i / w = q; omega)]
    exact hbits i hi
  · rw [hm, Function.update_of_ne (by generalize bs.length / w = q; omega)]
    exact hinv

theorem recOutSt_preserve_mem {fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {isB : Bool}
    {xs : List (BitVec 8)} {c c' : RAMCfg numRegs} (hR : RecOutSt w fp hp m0 q0 isB xs c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hreg : ∀ i : Fin numRegs, IsCoreReg i → c'.data.regs i = c.data.regs i) :
    RecOutSt w fp hp m0 q0 isB xs c' :=
  ⟨appendSt17_preserve_mem hR.1 hq hm hreg, (congrFun hm (hp + sRem)).trans hR.2⟩

theorem recOutSt_preserve_upd {fp hp s val : Nat} {m0 : Nat → Nat} {q0 : Nat} {isB : Bool}
    {xs : List (BitVec 8)} {c c' : RAMCfg numRegs} (hR : RecOutSt w fp hp m0 q0 isB xs c)
    (hs1 : 1 ≤ s) (hs15 : s ≤ 15) (hq : c'.queries = c.queries)
    (hm : c'.data.mem = Function.update c.data.mem (hp + s) val)
    (hreg : ∀ i : Fin numRegs, IsCoreReg i → c'.data.regs i = c.data.regs i) :
    RecOutSt w fp hp m0 q0 isB xs c' := by
  refine ⟨appendSt17_preserve_upd hR.1 hs15 hq hm hreg, ?_⟩
  rw [hm, Function.update_of_ne (by unfold sRem; omega)]
  exact hR.2

theorem keepCore_of_mem_eq {hp : Nat} {c c' : RAMCfg numRegs} (hm : c'.data.mem = c.data.mem) :
    KeepCore hp c c' :=
  fun k _ _ _ _ _ => congrFun hm (hp + k)

theorem keepCore_upd {hp s val : Nat} {c c' : RAMCfg numRegs}
    (hs : s = 2 ∨ s = 3 ∨ s = 6)
    (hm : c'.data.mem = Function.update c.data.mem (hp + s) val) :
    KeepCore hp c c' := by
  intro k _ _ h2 h3 h6
  rw [hm, Function.update_of_ne (by rcases hs with rfl | rfl | rfl <;> omega)]

theorem keepNo2_of_mem_eq {hp : Nat} {c c' : RAMCfg numRegs} (hm : c'.data.mem = c.data.mem) :
    KeepNo2 hp c c' :=
  fun k _ _ _ => congrFun hm (hp + k)

theorem keepNo2_upd2 {hp val : Nat} {c c' : RAMCfg numRegs}
    (hm : c'.data.mem = Function.update c.data.mem (hp + 2) val) :
    KeepNo2 hp c c' := by
  intro k _ _ h2
  rw [hm, Function.update_of_ne (by omega)]

theorem keepNo26_of_mem_eq {hp : Nat} {c c' : RAMCfg numRegs} (hm : c'.data.mem = c.data.mem) :
    KeepNo26 hp c c' :=
  fun k _ _ _ _ => congrFun hm (hp + k)

theorem keepNo26_upd {hp s val : Nat} {c c' : RAMCfg numRegs}
    (hs : s = 2 ∨ s = 6)
    (hm : c'.data.mem = Function.update c.data.mem (hp + s) val) :
    KeepNo26 hp c c' := by
  intro k _ _ h2 h6
  rw [hm, Function.update_of_ne (by rcases hs with rfl | rfl <;> omega)]

theorem keepNo3_of_mem_eq {hp : Nat} {c c' : RAMCfg numRegs} (hm : c'.data.mem = c.data.mem) :
    KeepNo3 hp c c' :=
  fun k _ _ _ => congrFun hm (hp + k)

theorem keepNo3_upd3 {hp val : Nat} {c c' : RAMCfg numRegs}
    (hm : c'.data.mem = Function.update c.data.mem (hp + 3) val) :
    KeepNo3 hp c c' := by
  intro k _ _ h3
  rw [hm, Function.update_of_ne (by omega)]

/-- `rdBitCode` under `RecOutSt` given `SliceAt w m1 a hp S ([b] ++ rest)`. -/
theorem rec_rdBit_det (o a S : Nat) (hb : BlockAt p o rdBitCode)
    (fp hp : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB b : Bool) (rest : List Bool)
    (xs : List (BitVec 8)) (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hsl : SliceAt w m1 a hp S ([b] ++ rest)) :
    DetB (spec := spec) w M p o 9
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (execs rdBitCode)
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs c' ∧
        c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = b.toNat ∧ c'.data.regs u4 = 0)
      9 := by
  have hsl_b : SliceAt w m1 a hp S [b] := hsl.left
  have hfa : Fits w (a + S / w) :=
    hsl_b.fits_addr0 (by simp) (fits_mono hfh (by omega))
  have hfS : Fits w S := fits_mono hsl_b.1 (by omega)
  refine (rdBit_det (spec := spec) (M := M) o hb a S hw hfa hfS).mono'
    (fun _ ⟨hR, hxA, hxS⟩ => ⟨hR.1.2.2.2.1, hR.1.2.2.2.2.1, hxA, hxS⟩)
    (fun c _ ⟨hR, _, _⟩ ⟨hq, hm, hK, hu3, hu4⟩ => ?_)
    le_rfl
  have hsl_c : SliceAt w c.data.mem a hp S [b] :=
    hsl_b.ext_mem hR.1.2.2.2.2.2.2.2.2.1
  exact ⟨recOutSt_preserve_mem hR hq hm (fun i hi => hK i hi.lt11),
    hm, hK, hu3.trans (rdBit_of_slice hsl_c), hu4⟩

/-- `rdKCode 4 8` under `RecOutSt` given `SliceAt w m1 a hp S (BitCodec.encode v ++ rest)`. -/
theorem rec_rd32_det (o a S : Nat) (hb : BlockAt p o (rdKCode 4 8))
    (fp hp : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (v : BitVec 32) (rest : List Bool)
    (xs : List (BitVec 8)) (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hsl : SliceAt w m1 a hp S (BitCodec.encode v ++ rest)) :
    DetB (spec := spec) w M p o 27
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (execs (rdKCode 4 8))
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs c' ∧
        c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = v.toNat)
      27 := by
  have hsl_v : SliceAt w m1 a hp S (BitCodec.encode v) := hsl.left
  have hv_len : (BitCodec.encode v).length = 32 := encode_bv_length v
  have hfa : Fits w (a + S / w + 1) :=
    hsl_v.fits_addr1 (by rw [hv_len]; decide) (fits_mono hfh (by omega))
  have hfS : Fits w S := fits_mono hsl_v.1 (by omega)
  refine (rdK_det (spec := spec) (M := M) o 4 8 hb a S hw (by decide) (by decide) (by decide)
    hfa hfS).mono'
    (fun _ ⟨hR, hxA, hxS⟩ => ⟨hR.1.2.2.2.1, hR.1.2.2.2.2.1, hxA, hxS⟩)
    (fun c _ ⟨hR, _, _⟩ ⟨hq, hm, hK, hu3⟩ => ?_)
    le_rfl
  have hsl_c : SliceAt w c.data.mem a hp S (BitCodec.encode v) :=
    hsl_v.ext_mem hR.1.2.2.2.2.2.2.2.2.1
  exact ⟨recOutSt_preserve_mem hR hq hm (fun i hi => hK i hi.lt11),
    hm, hK, hu3.trans (rd32_of_slice hw v hsl_c)⟩

/-- Freeze initial state `c0` so relational postconditions (`KeepScr1`/`KeepNo3`/...) become unary. -/
private theorem recParam0 {o l t : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : ∀ c0, ∃ g, DetB (spec := spec) w M p o l (fun c => Pre c ∧ c = c0) g (fun _ c' => Q c0 c') t) :
    ∃ g, DetB (spec := spec) w M p o l Pre g Q t :=
  det_param Pre id (fun c0 c => Pre c ∧ c = c0) Q (fun _ hc => ⟨hc, rfl⟩) fun c0 =>
    let ⟨g, hg⟩ := h c0
    ⟨g, hg.mono' (fun _ h => h) (fun _ _ ⟨_, hc0⟩ hq _ => hc0 ▸ hq) le_rfl⟩

/-- Top-down sequencing combinator for unary `RecOutSt` postconditions. -/
private theorem recSeq {o la l tA t : Nat} {Pre Mid Post : RAMCfg numRegs → Prop}
    (hA : ∃ gA, DetB (spec := spec) w M p o la Pre gA (fun _ c' => Mid c') tA)
    (hB : ∃ gB, DetB (spec := spec) w M p (o + la) (l - la) Mid gB (fun _ c'' => Post c'') (t - tA))
    (hl : la ≤ l := by omega) (ht : tA ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c'' => Post c'') t :=
  detSeqEx hA hB rfl (by omega) (by omega)

/-- Lift an existential `DetB` with relational postcondition into a unary postcondition. -/
private theorem recLiftQ {o l t : Nat} {Pre Pre' Post : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : ∃ g, DetB (spec := spec) w M p o l Pre g Q t)
    (hPre : ∀ c, Pre' c → Pre c) (hPost : ∀ c c', Pre' c → Q c c' → Post c') :
    ∃ g, DetB (spec := spec) w M p o l Pre' g (fun _ c' => Post c') t :=
  let ⟨_, hg⟩ := h; detLiftEx hg hPre hPost

/-- Empty straight-line arm (`0` instrs, `0` steps) wrapped in `∃ g, DetB`. -/
private theorem recNil {o : Nat} {Pre Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o []) (h : ∀ c, Pre c → Post c) :
    ∃ g, DetB (spec := spec) w M p o 0 Pre g (fun _ c' => Post c') 0 :=
  ⟨execs [], (det_straight (spec := spec) (w := w) (M := M) (p := p) [] o hb).mono'
    (fun _ _ => trivial) (fun _ _ hp _ => h _ hp) le_rfl⟩

/-- `det_loop_done` when `Pre` starts with `RecOutSt` (auto-discharging `goto`). -/
private theorem recLDone {o lb : Nat} {fp hp : Nat} {m1 : Nat → Nat} {q0 : Nat} {isB : Bool}
    {xs : List (BitVec 8)} {cnd : RAMCond numRegs} {R : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hcnd : ∀ c, c.pc = o → RecOutSt w fp hp m1 q0 isB xs c ∧ R c → condHolds c cnd = true)
    (hRGoto : ∀ c pc', R c → R (goto c pc') := by intro _ _ h; exact h) :
    ∃ g, DetB (spec := spec) w M p o (lb + 2)
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ R c) g
      (fun _ c' => RecOutSt w fp hp m1 q0 isB xs c' ∧ R c') 1 :=
  det_loop_done cnd _ hbr (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hRGoto _ _ hr⟩) hcnd

/-- `det_loop_step` taking existential `DetB`s directly (auto-discharging `goto`). -/
private theorem recLStep {o oB lb t1 t2 : Nat} {fp hp : Nat} {m1 : Nat → Nat} {q0 : Nat}
    {isB : Bool} {xs1 xs2 : List (BitVec 8)} {cnd : RAMCond numRegs}
    {R1 R2 Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hcnd : ∀ c, c.pc = o → RecOutSt w fp hp m1 q0 isB xs1 c ∧ R1 c → condHolds c cnd = false)
    (hBody : ∃ g1, DetB (spec := spec) w M p oB lb
      (fun c => RecOutSt w fp hp m1 q0 isB xs1 c ∧ R1 c) g1
      (fun _ c1 => RecOutSt w fp hp m1 q0 isB xs2 c1 ∧ R2 c1) t1)
    (hRest : ∃ g2, DetB (spec := spec) w M p o (lb + 2)
      (fun c => RecOutSt w fp hp m1 q0 isB xs2 c ∧ R2 c) g2 (fun _ c2 => Post c2) t2)
    (hR1G : ∀ c pc', R1 c → R1 (goto c pc') := by intro _ _ h; exact h)
    (hR2G : ∀ c pc', R2 c → R2 (goto c pc') := by intro _ _ h; exact h)
    (hoB : o + 1 = oB := by omega) :
    ∃ g, DetB (spec := spec) w M p o (lb + 2)
      (fun c => RecOutSt w fp hp m1 q0 isB xs1 c ∧ R1 c) g (fun _ c2 => Post c2) (t1 + 2 + t2) :=
  let ⟨_, hB⟩ := hBody; let ⟨_, hR⟩ := hRest
  det_loop_step cnd _ _ Post hbr hj
    (fun _ _ ⟨hRec, hr⟩ => ⟨recOutSt_goto _ hRec, hR1G _ _ hr⟩)
    (fun _ _ ⟨hRec, hr⟩ => ⟨recOutSt_goto _ hRec, hR2G _ _ hr⟩) hcnd hB hR hoB

/-- Shared `emitCPack bs o ++ [.const u3 1]` helper (`segB1_det` & `b4EkLoop_det`). -/
private theorem emitPackSetU3_det (bs : List (BitVec 8)) (o : Nat)
    (hb : BlockAt p o (emitCPack bs o ++ [.const u3 1]))
    (fp hp : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hlen : bs.length ≤ 8) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o ((emitCPack bs o).length + 1)
      (RecOutSt w fp hp m1 q0 isB xs) g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ bs) c' ∧ KeepScr1 hp c c' ∧
        c'.data.regs xS = c.data.regs xS ∧ c'.data.regs u3 = 1)
      (38 * bs.length + (loadPackBytes bs).length + 4) := by
  obtain ⟨hbP, hbC⟩ := blkSplit (oB := o + (emitCPack bs o).length) hb rfl
  obtain ⟨gP, hgP⟩ := emitCPack_det (spec := spec) (M := M) bs o hbP fp hp m1 q0 isB xs hw hlen hfh
  have hC := recConst_det (spec := spec) (M := M) (o + (emitCPack bs o).length) u3 1 hbC
    fp hp m1 q0 isB (xs ++ bs) (fits_64 hw (by decide)) (by decide)
  exact ⟨_, (det_seq hgP hC (fun _ _ _ h => h.1)).mono' (fun _ h => h)
    (fun _ _ _ ⟨⟨_, hscr1, hxS1⟩, hR2, hm2, hu3, hK2⟩ =>
      ⟨hR2, keepScr1_trans hscr1 (keepScr1_of_mem_eq hm2), (hK2 xS (by decide)).trans hxS1, hu3⟩) le_rfl⟩

/-- Shared `emitCPack bs o ++ (ldScr 1 xA ++ emitCRaw32 ...)` helper (`emitPack2/3Raw32_det`). -/
private theorem emitPackRaw32_det (bs : List (BitVec 8)) (o : Nat)
    (hb : BlockAt p o (emitCPack bs o ++ (ldScr 1 xA ++ emitCRaw32 (o + (emitCPack bs o).length + 3))))
    (fp hp a S0 : Nat) (bs32 : List (BitVec 8)) (m1 : Nat → Nat) (q0 : Nat)
    (isB : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hlen : bs.length ≤ 8) (hlen32 : bs32.length = 32)
    (hsl : SliceAt w m1 a hp S0 (bs32.flatMap BitCodec.encode))
    (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o ((emitCPack bs o).length + 68)
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem (hp + 1) = a ∧ c.data.regs xS = S0) g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ (bs ++ bs32)) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 256)
      (38 * bs.length + (loadPackBytes bs).length + 2006) := by
  obtain ⟨hbP, hb1⟩ := blkSplit (oB := o + (emitCPack bs o).length) hb rfl
  obtain ⟨hbL, hbR⟩ := blkSplit (oB := o + (emitCPack bs o).length + 3) hb1 (by simp)
  have hraw_len : (bs32.flatMap BitCodec.encode).length = 256 := by rw [flatMap_enc8_length, hlen32]
  obtain ⟨gP, hgP⟩ := emitCPack_det (spec := spec) (M := M) bs o hbP fp hp m1 q0 isB xs hw hlen hfh
  have hL := recLdScr_det (spec := spec) (M := M) (o + (emitCPack bs o).length) 1 xA hbL
    fp hp m1 q0 isB (xs ++ bs) hw (by decide) (by decide) (by decide) (fits_mono hfh (by omega))
  obtain ⟨gR, hgR⟩ := emitCRaw32_det (spec := spec) (M := M) (o + (emitCPack bs o).length + 3) hbR
    fp hp a S0 bs32 m1 q0 isB (xs ++ bs) hw hlen32
    (fun i hi => hsl.2.1 i (by rw [hraw_len]; exact hi))
    (fun i hi => hsl.2.2 i (by rw [hraw_len]; exact hi)) (by simpa [hraw_len] using hsl.1) hfh
  refine recParam0 fun c0 => ?_
  have d1 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => (RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem (hp + 1) = a ∧ c.data.regs xS = S0) ∧ c = c0)
    (Post := fun c1 => RecOutSt w fp hp m1 q0 isB (xs ++ bs) c1 ∧ KeepScr1 hp c0 c1 ∧
      c1.data.mem (hp + 1) = a ∧ c1.data.regs xS = S0)
    hgP (fun _ h => h.1.1) (fun _ _ ⟨⟨_, hs1, hxS⟩, hc0⟩ ⟨hR1, hscr1, hxS1⟩ => by
      subst hc0; exact ⟨hR1, hscr1, (hscr1 1 le_rfl (by decide)).trans hs1, hxS1.trans hxS⟩)
  have d2 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c1 => RecOutSt w fp hp m1 q0 isB (xs ++ bs) c1 ∧ KeepScr1 hp c0 c1 ∧
      c1.data.mem (hp + 1) = a ∧ c1.data.regs xS = S0)
    (Post := fun c2 => RecOutSt w fp hp m1 q0 isB (xs ++ bs) c2 ∧ KeepScr1 hp c0 c2 ∧
      c2.data.regs xA = a ∧ c2.data.regs xS = S0)
    hL (fun _ h => h.1) (fun _ _ ⟨_, hscr1, hs1, hxS⟩ ⟨hR2, hm2, hxA2, hK2⟩ =>
      ⟨hR2, keepScr1_trans hscr1 (keepScr1_of_mem_eq hm2), hxA2.trans hs1,
       (hK2 xS (by decide) (by decide)).trans hxS⟩)
  have d3 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c2 => RecOutSt w fp hp m1 q0 isB (xs ++ bs) c2 ∧ KeepScr1 hp c0 c2 ∧
      c2.data.regs xA = a ∧ c2.data.regs xS = S0)
    (Post := fun c' => RecOutSt w fp hp m1 q0 isB (xs ++ (bs ++ bs32)) c' ∧ KeepScr1 hp c0 c' ∧
      c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 256)
    hgR (fun _ ⟨hR, _, hxA, hxS⟩ => ⟨hR, hxA, hxS⟩)
    (fun _ _ ⟨_, hscr2, _, _⟩ ⟨hR3, hscr3, hxA3, hxS3⟩ =>
      ⟨by simpa only [List.append_assoc] using hR3, keepScr1_trans hscr2 hscr3, hxA3, hxS3⟩)
  exact detSeqEx (detSeqEx d1 d2 rfl rfl le_rfl) d3 (by omega) (by omega) (by omega)

theorem emitPack2Raw32_det (b1 b2 : BitVec 8) (o : Nat)
    (hb : BlockAt p o (emitPack2Raw32Code b1 b2 o))
    (fp hp a S0 : Nat) (bs32 : List (BitVec 8)) (m1 : Nat → Nat) (q0 : Nat)
    (isB : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hlen32 : bs32.length = 32)
    (hsl : SliceAt w m1 a hp S0 (bs32.flatMap BitCodec.encode))
    (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 119
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.regs xS = S0)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ ([b1, b2] ++ bs32)) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 256)
      2100 := by
  obtain ⟨g, hg⟩ := emitPackRaw32_det (spec := spec) (M := M) [b1, b2] o hb fp hp a S0 bs32 m1 q0
    isB xs hw (by simp) hlen32 hsl hfh
  exact ⟨g, (DetB.len_eq hg (by simp)).mono' (fun _ h => h) (fun _ _ _ h => h) (by simp [loadPackBytes])⟩

theorem emitPack3Raw32_det (b1 b2 b3 : BitVec 8) (o : Nat)
    (hb : BlockAt p o (emitPack3Raw32Code b1 b2 b3 o))
    (fp hp a S0 : Nat) (bs32 : List (BitVec 8)) (m1 : Nat → Nat) (q0 : Nat)
    (isB : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hlen32 : bs32.length = 32)
    (hsl : SliceAt w m1 a hp S0 (bs32.flatMap BitCodec.encode))
    (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 127
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.regs xS = S0)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ ([b1, b2, b3] ++ bs32)) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 256)
      2150 := by
  obtain ⟨g, hg⟩ := emitPackRaw32_det (spec := spec) (M := M) [b1, b2, b3] o hb fp hp a S0 bs32 m1 q0
    isB xs hw (by simp) hlen32 hsl hfh
  exact ⟨g, (DetB.len_eq hg (by simp)).mono' (fun _ h => h) (fun _ _ _ h => h) (by simp [loadPackBytes])⟩

theorem emitReadU32Fld_det (tag : BitVec 8) (o : Nat)
    (hb : BlockAt p o (emitReadU32FldCode tag o))
    (fp hp a S0 : Nat) (v : BitVec 32) (rest : List Bool) (m1 : Nat → Nat) (q0 : Nat)
    (isB : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hsl : SliceAt w m1 a hp S0 (BitCodec.encode v ++ rest))
    (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 92
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.regs xA = a ∧ c.data.regs xS = S0)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ u32Fld tag v.toNat) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 32)
      350 := by
  obtain ⟨hbR, hb1⟩ := blkSplit (oB := o + 27)
    (by unfold emitReadU32FldCode at hb; simpa only [List.append_assoc] using hb :
      BlockAt p o (rdKCode 4 8 ++ ((const32 u5 ++ [.bin .add xS xS u5, .copy xA u3]) ++
        (emitCU32C tag (o + 33) ++ ldScr 1 xA)))) (by simp)
  obtain ⟨hbM, hb2⟩ := blkSplit (oB := o + 33) hb1 (by simp)
  obtain ⟨hbE, hbL⟩ := blkSplit (oB := o + 89) hb2 (by simp)
  have hfS32 : Fits w (S0 + 32) := by have h1 := hsl.left.1; rw [encode_bv_length] at h1; exact h1
  have hR := rec_rd32_det (spec := spec) (M := M) o a S0 hbR fp hp m1 q0 isB v rest xs hw hfh hsl
  obtain ⟨gE, hgE⟩ := emitCU32C_det (spec := spec) (M := M) tag (o + 33) hbE fp hp v.toNat m1 q0 isB xs hw v.isLt hfh
  have hL := recLdScr_det (spec := spec) (M := M) (o + 89) 1 xA hbL fp hp m1 q0 isB (xs ++ u32Fld tag v.toNat)
    hw (by decide) (by decide) (by decide) (fits_mono hfh (by omega))
  refine recParam0 fun c0 => ?_
  have d1 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => (RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem (hp + 1) = a ∧ c.data.regs xA = a ∧ c.data.regs xS = S0) ∧ c = c0)
    (Post := fun c1 => RecOutSt w fp hp m1 q0 isB xs c1 ∧ KeepScr1 hp c0 c1 ∧ c1.data.mem (hp + 1) = a ∧
      c1.data.regs xS = S0 ∧ c1.data.regs u3 = v.toNat)
    hR (fun _ ⟨⟨hRec, _, hxA, hxS⟩, _⟩ => ⟨hRec, hxA, hxS⟩)
    (fun _ _ ⟨⟨_, hs1, _, hxS⟩, hc0⟩ ⟨hR1, hm1', hK1, hu3⟩ => by
      subst hc0; exact ⟨hR1, keepScr1_of_mem_eq hm1', (congrFun hm1' (hp + 1)).trans hs1, (hK1 xS (by decide)).trans hxS, hu3⟩)
  have d2 : ∃ g, DetB (spec := spec) w M p (o + 27) 6
      (fun c1 => RecOutSt w fp hp m1 q0 isB xs c1 ∧ KeepScr1 hp c0 c1 ∧ c1.data.mem (hp + 1) = a ∧
        c1.data.regs xS = S0 ∧ c1.data.regs u3 = v.toNat) g
      (fun _ c2 => RecOutSt w fp hp m1 q0 isB xs c2 ∧ KeepScr1 hp c0 c2 ∧ c2.data.mem (hp + 1) = a ∧
        c2.data.regs xA = v.toNat ∧ c2.data.regs xS = S0 + 32) 6 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 27) hbM).mono'
      (fun _ ⟨_, _, _, hxS, _⟩ => by
        det_simp [const32, hxS]
        exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide), hfS32⟩)
      (fun _ _ ⟨hRec, hscr, hs1, hxS, hu3⟩ _ =>
        ⟨recOutSt_of_mem_regs hRec rfl rfl (by intro r hr; simp +decide [recCoreRegs] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> det_simp [const32]),
         hscr, hs1, by det_simp [const32, hu3], by det_simp [const32, hxS]⟩) le_rfl⟩
  have d3 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c2 => RecOutSt w fp hp m1 q0 isB xs c2 ∧ KeepScr1 hp c0 c2 ∧ c2.data.mem (hp + 1) = a ∧
      c2.data.regs xA = v.toNat ∧ c2.data.regs xS = S0 + 32)
    (Post := fun c3 => RecOutSt w fp hp m1 q0 isB (xs ++ u32Fld tag v.toNat) c3 ∧ KeepScr1 hp c0 c3 ∧
      c3.data.mem (hp + 1) = a ∧ c3.data.regs xS = S0 + 32)
    hgE (fun _ ⟨hRec, _, _, hxA, _⟩ => ⟨hRec, hxA⟩)
    (fun _ _ ⟨_, hscr2, hs1, _, hxS⟩ ⟨hR3, hscr3, hxS3⟩ =>
      ⟨hR3, keepScr1_trans hscr2 hscr3, (hscr3 1 le_rfl (by decide)).trans hs1, hxS3.trans hxS⟩)
  have d4 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c3 => RecOutSt w fp hp m1 q0 isB (xs ++ u32Fld tag v.toNat) c3 ∧ KeepScr1 hp c0 c3 ∧
      c3.data.mem (hp + 1) = a ∧ c3.data.regs xS = S0 + 32)
    (Post := fun c' => RecOutSt w fp hp m1 q0 isB (xs ++ u32Fld tag v.toNat) c' ∧ KeepScr1 hp c0 c' ∧
      c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 32)
    hL (fun _ h => h.1) (fun _ _ ⟨_, hscr3, hs1, hxS⟩ ⟨hR4, hm4, hxA4, hK4⟩ =>
      ⟨hR4, keepScr1_trans hscr3 (keepScr1_of_mem_eq hm4), hxA4.trans hs1, (hK4 xS (by decide) (by decide)).trans hxS⟩)
  exact detSeqEx (detSeqEx (detSeqEx d1 d2 rfl rfl le_rfl) d3 rfl rfl le_rfl) d4 rfl rfl (by omega)

theorem emitScrU32Fld_det (s : Nat) (tag : BitVec 8) (o : Nat)
    (hb : BlockAt p o (emitScrU32FldCode s tag o))
    (fp hp u : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hs : s ≤ 15) (hu : u < 2 ^ 32) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 59
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem (hp + s) = u)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ u32Fld tag u) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
      310 := by
  obtain ⟨hbL, hbE⟩ := blkSplit (oB := o + 3) hb (by simp)
  have hL := recLdScr_det (spec := spec) (M := M) o s xA hbL fp hp m1 q0 isB xs hw hs
    (by decide) (by decide) (fits_mono hfh (by omega))
  obtain ⟨gE, hgE⟩ := emitCU32C_det (spec := spec) (M := M) tag (o + 3) hbE fp hp u m1 q0 isB xs hw hu hfh
  refine recParam0 fun c0 => ?_
  have d1 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => (RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem (hp + s) = u) ∧ c = c0)
    (Post := fun c1 => RecOutSt w fp hp m1 q0 isB xs c1 ∧ KeepScr1 hp c0 c1 ∧
      c1.data.regs xA = u ∧ c1.data.regs xS = c0.data.regs xS)
    hL (fun _ h => h.1.1) (fun _ _ ⟨⟨_, hms⟩, hc0⟩ ⟨hR1, hm1', hxA1, hK1⟩ => by
      subst hc0; exact ⟨hR1, keepScr1_of_mem_eq hm1', hxA1.trans hms, hK1 xS (by decide) (by decide)⟩)
  have d2 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c1 => RecOutSt w fp hp m1 q0 isB xs c1 ∧ KeepScr1 hp c0 c1 ∧
      c1.data.regs xA = u ∧ c1.data.regs xS = c0.data.regs xS)
    (Post := fun c' => RecOutSt w fp hp m1 q0 isB (xs ++ u32Fld tag u) c' ∧ KeepScr1 hp c0 c' ∧
      c'.data.regs xS = c0.data.regs xS)
    hgE (fun _ ⟨hR, _, hxA, _⟩ => ⟨hR, hxA⟩)
    (fun _ _ ⟨_, hscr1, _, hxS⟩ ⟨hR2, hscr2, hxS2⟩ => ⟨hR2, keepScr1_trans hscr1 hscr2, hxS2.trans hxS⟩)
  exact detSeqEx d1 d2 rfl rfl (by omega)

/-- Stage B0 spec (`68` instrs, `560` steps): emits `0x0a :: leb (totLen % 2 ^ 64)`. -/
theorem segB0_det (o : Nat) (hb : BlockAt p o (segB0Code o))
    (fp hp a totLen S0 : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool)
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 68
      (fun c => RecOutSt w fp hp m1 q0 isB [] c ∧
        c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = totLen ∧ c.data.regs xS = S0)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (0x0a#8 :: leb (totLen % 2 ^ 64)) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S0)
      560 := by
  obtain ⟨hb0, hb1⟩ := blkSplit (oB := o + 3) hb (by simp)
  obtain ⟨hbE, hb2⟩ := blkSplit (oB := o + 65) hb1 (by simp)
  have h0 := recLdScr_det (spec := spec) (M := M) o 3 xA hb0 fp hp m1 q0 isB [] hw
    (by decide) (by decide) (by decide) (fits_mono hfh (by omega))
  obtain ⟨gE, hgE⟩ := emitCLenHdr_det (spec := spec) (M := M) 0x0a#8 (o + 3) hbE fp hp totLen m1 q0 isB [] hw hfh
  have h2 := recLdScr_det (spec := spec) (M := M) (o + 65) 1 xA hb2 fp hp m1 q0 isB
    (0x0a#8 :: leb (totLen % 2 ^ 64)) hw (by decide) (by decide) (by decide) (fits_mono hfh (by omega))
  refine recParam0 fun c0 => ?_
  have d1 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => (RecOutSt w fp hp m1 q0 isB [] c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = totLen ∧ c.data.regs xS = S0) ∧ c = c0)
    (Post := fun c1 => RecOutSt w fp hp m1 q0 isB [] c1 ∧ KeepScr1 hp c0 c1 ∧ c1.data.mem (hp + 1) = a ∧ c1.data.regs xA = totLen ∧ c1.data.regs xS = S0)
    h0 (fun _ h => h.1.1) (fun _ _ ⟨⟨_, hs1, hs3, hxS⟩, hc0⟩ ⟨hR1, hm1', hxA1, hK1⟩ => by
      subst hc0; exact ⟨hR1, keepScr1_of_mem_eq hm1', (congrFun hm1' (hp + 1)).trans hs1, hxA1.trans hs3, (hK1 xS (by decide) (by decide)).trans hxS⟩)
  have d2 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c1 => RecOutSt w fp hp m1 q0 isB [] c1 ∧ KeepScr1 hp c0 c1 ∧ c1.data.mem (hp + 1) = a ∧ c1.data.regs xA = totLen ∧ c1.data.regs xS = S0)
    (Post := fun c2 => RecOutSt w fp hp m1 q0 isB (0x0a#8 :: leb (totLen % 2 ^ 64)) c2 ∧ KeepScr1 hp c0 c2 ∧ c2.data.mem (hp + 1) = a ∧ c2.data.regs xS = S0)
    hgE (fun _ ⟨hR, _, _, hxA, _⟩ => ⟨hR, hxA⟩)
    (fun _ _ ⟨_, hscr1, hs1, _, hxS⟩ ⟨hR2, hscr2, hxS2⟩ =>
      ⟨by simpa using hR2, keepScr1_trans hscr1 hscr2, (hscr2 1 le_rfl (by decide)).trans hs1, hxS2.trans hxS⟩)
  have d3 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c2 => RecOutSt w fp hp m1 q0 isB (0x0a#8 :: leb (totLen % 2 ^ 64)) c2 ∧ KeepScr1 hp c0 c2 ∧ c2.data.mem (hp + 1) = a ∧ c2.data.regs xS = S0)
    (Post := fun c' => RecOutSt w fp hp m1 q0 isB (0x0a#8 :: leb (totLen % 2 ^ 64)) c' ∧ KeepScr1 hp c0 c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S0)
    h2 (fun _ h => h.1) (fun _ _ ⟨_, hscr2, hs1, hxS⟩ ⟨hR3, hm3, hxA3, hK3⟩ =>
      ⟨hR3, keepScr1_trans hscr2 (keepScr1_of_mem_eq hm3), hxA3.trans hs1, (hK3 xS (by decide) (by decide)).trans hxS⟩)
  exact detSeqEx (detSeqEx d1 d2 rfl rfl le_rfl) d3 rfl rfl (by omega)

/-- Helper for the shared bottom tail of `b1KeyStepBody`: optional `ldScr 1 xA ++ emitCRaw32` +
`s3 += 1` + `u4 := 3` (`80` instructions). -/
private theorem b1KeyStepTail_det (oB : Nat)
    (hb : BlockAt p (oB + 198)
      ([.const u4 0] ++
        iteCode (.eq u3 u4) (ldScr 1 xA ++ emitCRaw32 (oB + 203)) [] (oB + 199) ++
        ldScr 3 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 3 u1 ++ [.const u4 3]))
    (fp hp a S k : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool)
    (xs : List (BitVec 8)) (opt32 : Option (List (BitVec 8))) (rest : List Bool)
    (hw : 64 ≤ w) (hk : k < 3) (hfh : Fits w (hp + 108020))
    (hlen32 : ∀ bs, opt32 = some bs → bs.length = 32)
    (hsl : SliceAt w m1 a hp S ((opt32.getD []).flatMap BitCodec.encode ++ rest)) :
    ∃ g, DetB (spec := spec) w M p (oB + 198) 80
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = k ∧
        c.data.regs xS = S ∧ c.data.regs u3 = (if opt32.isSome then 1 else 0))
      g
      (fun c c' =>
        RecOutSt w fp hp m1 q0 isB (xs ++ (opt32.getD [])) c' ∧
        KeepNo3 hp c c' ∧
        c'.data.mem (hp + 3) = k + 1 ∧
        (opt32.isSome → c'.data.regs xA = a) ∧
        c'.data.regs xS = S + (if opt32.isSome then 256 else 0) ∧
        c'.data.regs u1 = k + 1 ∧ c'.data.regs u4 = 3)
      2050 := by
  let armRaw := ldScr 1 xA ++ emitCRaw32 (oB + 203)
  let incTail := ldScr 3 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 3 u1 ++ [.const u4 3]
  obtain ⟨hbZ, hbs1⟩ := blkSplit (oB := oB + 199)
    (by simpa only [armRaw, incTail, List.append_assoc] using hb :
      BlockAt p (oB + 198) ([.const u4 0] ++ (iteCode (.eq u3 u4) armRaw [] (oB + 199) ++ incTail))) (by simp)
  obtain ⟨hbI, hbInc⟩ := blkSplit (oB := oB + 269) hbs1 (by simp [armRaw])
  refine recParam0 fun c0 => ?_
  let Mid1 : RAMCfg numRegs → Prop := fun c1 =>
    RecOutSt w fp hp m1 q0 isB xs c1 ∧ KeepScr1 hp c0 c1 ∧ c1.data.mem (hp + 1) = a ∧
    c1.data.mem (hp + 3) = k ∧ c1.data.regs xS = S ∧
    c1.data.regs u3 = (if opt32.isSome then 1 else 0) ∧ c1.data.regs u4 = 0
  let Mid2 : RAMCfg numRegs → Prop := fun c2 =>
    RecOutSt w fp hp m1 q0 isB (xs ++ (opt32.getD [])) c2 ∧ KeepScr1 hp c0 c2 ∧
    c2.data.mem (hp + 3) = k ∧ (opt32.isSome → c2.data.regs xA = a) ∧
    c2.data.regs xS = S + (if opt32.isSome then 256 else 0)
  have dZ := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => (RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = k ∧
      c.data.regs xS = S ∧ c.data.regs u3 = (if opt32.isSome then 1 else 0)) ∧ c = c0)
    (Post := Mid1)
    (recConst_det (oB + 198) u4 0 hbZ fp hp m1 q0 isB xs (fits_64 hw (by decide)) (by decide))
    (fun _ h => h.1.1) (fun _ _ ⟨⟨_, hs1, hs3, hxS, hu3⟩, hc0⟩ ⟨hR', hm', hu4', hK'⟩ => by
      subst hc0; exact ⟨hR', keepScr1_of_mem_eq hm', (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
        (hK' xS (by decide)).trans hxS, (hK' u3 (by decide)).trans hu3, hu4'⟩)
  have dI : ∃ gI, DetB (spec := spec) w M p (oB + 199) 70 Mid1 gI (fun _ c2 => Mid2 c2) 2006 := by
    cases opt32 with
    | none =>
      exact recIteT (ot := oB + 269) (lt := 0) (tT := 0) (PreT := Mid1) hbI
        (fun _ _ hc => by simp [condHolds, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2])
        (fun hbT => ⟨execs [], (det_straight (spec := spec) (w := w) (M := M) (p := p) [] (oB + 269) hbT).mono'
          (fun _ _ => trivial)
          (fun _ _ ⟨hR, hscr, _, hs3, hxS, _, _⟩ _ => ⟨by simpa using hR, hscr, hs3, nofun, hxS⟩) le_rfl⟩)
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (by simp [armRaw]) rfl (by simp [armRaw]) (by omega)
    | some bs32 =>
      have h32 := hlen32 bs32 rfl; have hsl_bs := hsl.left
      have hraw_len : (bs32.flatMap BitCodec.encode).length = 256 := by rw [flatMap_enc8_length, h32]
      refine recIteF (PreE := Mid1) hbI (fun _ _ hc => by simp [condHolds, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2])
        (fun hbE => by
          obtain ⟨hbEL, hbER⟩ := blkSplit (oB := oB + 203) hbE (by simp)
          have dL := detLiftEx (spec := spec) (M := M) (Pre' := Mid1)
            (Post := fun c1 => RecOutSt w fp hp m1 q0 isB xs c1 ∧ KeepScr1 hp c0 c1 ∧
              c1.data.mem (hp + 3) = k ∧ c1.data.regs xA = a ∧ c1.data.regs xS = S)
            (recLdScr_det (oB + 200) 1 xA hbEL fp hp m1 q0 isB xs hw (by decide) (by decide) (by decide) (fits_mono hfh (by omega)))
            (fun _ h => h.1) (fun _ _ ⟨_, hscr, hs1, hs3, hxS, _, _⟩ ⟨hR', hm', hxA', hK'⟩ =>
              ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), (congrFun hm' _).trans hs3,
               hxA'.trans hs1, (hK' xS (by decide) (by decide)).trans hxS⟩)
          obtain ⟨gR, hgR⟩ := emitCRaw32_det (spec := spec) (M := M) (oB + 203) hbER fp hp a S bs32 m1 q0 isB xs hw h32
            (fun i hi => hsl_bs.2.1 i (by simpa [hraw_len] using hi))
            (fun i hi => hsl_bs.2.2 i (by simpa [hraw_len] using hi)) (by simpa [hraw_len] using hsl_bs.1) hfh
          have dR := detLiftEx (spec := spec) (M := M)
            (Pre' := fun c1 => RecOutSt w fp hp m1 q0 isB xs c1 ∧ KeepScr1 hp c0 c1 ∧
              c1.data.mem (hp + 3) = k ∧ c1.data.regs xA = a ∧ c1.data.regs xS = S)
            (Post := Mid2)
            hgR (fun _ ⟨hR, _, _, hxA, hxS⟩ => ⟨hR, hxA, hxS⟩)
            (fun _ _ ⟨_, hscr1, hs3_1, _, _⟩ ⟨hR2, hscr2, hxA2, hxS2⟩ =>
              ⟨by simpa using hR2, keepScr1_trans hscr1 hscr2, (hscr2 3 (by decide) (by decide)).trans hs3_1,
               fun _ => hxA2, by simpa using hxS2⟩)
          exact detSeqEx dL dR rfl rfl le_rfl)
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (by simp [armRaw]) (by simp [armRaw]) (by omega)
  have dInc := detLiftEx (spec := spec) (M := M) (Pre' := Mid2)
    (Post := fun c' => RecOutSt w fp hp m1 q0 isB (xs ++ (opt32.getD [])) c' ∧ KeepNo3 hp c0 c' ∧
      c'.data.mem (hp + 3) = k + 1 ∧ (opt32.isSome → c'.data.regs xA = a) ∧
      c'.data.regs xS = S + (if opt32.isSome then 256 else 0) ∧ c'.data.regs u1 = k + 1 ∧ c'.data.regs u4 = 3)
    (recIncScr3_det (oB + 269) k 3 (by simpa only [incTail, List.append_assoc] using hbInc)
      fp hp m1 q0 isB (xs ++ opt32.getD []) hw (fits_64 hw (by omega)) (fits_64 hw (by decide)) (fits_mono hfh (by omega)))
    (fun _ ⟨hR, _, hs3, _, _⟩ => ⟨hR, hs3⟩)
    (fun _ _ ⟨_, hscr, _, hxA, hxS⟩ ⟨hR', hm', hu1', hu4', hK'⟩ =>
      ⟨hR', (KeepNo3.of_keepScr1 hscr).trans (keepNo3_upd3 hm'), by rw [hm', Function.update_self],
       fun hs => (hK' xA (by decide) (by decide) (by decide)).trans (hxA hs),
       (hK' xS (by decide) (by decide) (by decide)).trans hxS, hu1', hu4'⟩)
  exact detSeqEx (detSeqEx dZ dI rfl rfl le_rfl) dInc rfl rfl (by omega)

/-- Stage B1 spec (`472` instrs, `7800` steps): emits Fields 1–5 (`sessionVersion`,
`localIdentity`, `remoteIdentity`, `rootKey`, `previousCounter`) and advances `xS` to `S_sc`. -/
theorem segB1_det (o : Nat) (hb : BlockAt p o (segB1Code o))
    (fp hp a S1 : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool)
    (ver prevCtr : BitVec 32) (locId : IdentityKey) (remId : Option IdentityKey)
    (rk : BitVec 256) (tail : List Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hsl : SliceAt w m1 a hp S1
      (BitCodec.encode ver ++
        (BitCodec.encode locId ++
          (BitCodec.encode remId ++
            (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++ tail)))))) :
    let remBits := if remId.isSome then 257 else 1
    let outB1 :=
      u32Fld 0x08#8 ver.toNat ++
      ([0x12#8, 0x21#8, 0x05#8] ++ locId.publicKey.bytes.toList) ++
      (remId.map fun r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList).getD [] ++
      ([0x22#8, 0x20#8] ++ keyToBytes32 rk) ++
      u32Fld 0x28#8 prevCtr.toNat
    ∃ g, DetB (spec := spec) w M p o 472
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.regs xA = a ∧ c.data.regs xS = S1)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ outB1) c' ∧
        KeepNo3 hp c c' ∧ c'.data.regs xA = a ∧
        c'.data.regs xS = S1 + 288 + remBits + 288)
      7800 := by
  intro remBits outB1
  have hrem_len : (BitCodec.encode remId).length = remBits := by
    dsimp only [remBits]; cases remId <;> simp [encode_opt_none, encode_opt_some, encode_idKey_len]
  have hrb_pos : 1 ≤ remBits := by dsimp only [remBits]; split_ifs <;> decide
  have hsl_loc : SliceAt w m1 a hp (S1 + 32)
      (BitCodec.encode locId ++ (BitCodec.encode remId ++ (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++ tail)))) := by
    simpa [encode_bv_length] using hsl.right
  have hsl_rem : SliceAt w m1 a hp (S1 + 288)
      (BitCodec.encode remId ++ (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++ tail))) := by
    simpa [encode_idKey_len, Nat.add_assoc] using hsl_loc.right
  have hsl_rk : SliceAt w m1 a hp (S1 + 288 + remBits)
      (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++ tail)) := by
    simpa [hrem_len, Nat.add_assoc] using hsl_rem.right
  have hsl_prev : SliceAt w m1 a hp (S1 + 288 + remBits + 256) (BitCodec.encode prevCtr ++ tail) := by
    simpa [encode_bv_length, Nat.add_assoc] using hsl_rk.right
  obtain ⟨hbF1, hbs1⟩ := blkSplit (oB := o + 92)
    (by unfold segB1Code at hb; simpa only [List.append_assoc] using hb :
      BlockAt p o (emitReadU32FldCode 0x08#8 o ++ ((([.const u1 0] ++ stScr 3 u1) ++ [.const u4 3]) ++
        (b1KeyStepLoop (o + 97) ++ (ldScr 1 xA ++ emitReadU32FldCode 0x28#8 (o + 380)))))) (by simp)
  obtain ⟨hbInit, hbs2⟩ := blkSplit (oB := o + 97) hbs1 (by simp)
  obtain ⟨hbLoop, hbs3⟩ := blkSplit (oB := o + 377) hbs2 (by simp)
  obtain ⟨hbLd1, hbF5⟩ := blkSplit (oB := o + 380) hbs3 (by simp)
  obtain ⟨hbrL, hbBody_raw, hjL⟩ := loop_parts 278 hbLoop
  let oB := o + 98
  let inE2 := emitCPack [0x22#8, 0x20#8] (oB + 10) ++ [.const u3 1]
  let inT1 := rdBitCode ++ [.const u5 1, .bin .add xS xS u5] ++
    iteCode (.eq u3 u4) (emitCPack [0x1a#8, 0x21#8, 0x05#8] (oB + 75) ++ [.const u3 1]) [.const u3 0] (oB + 74)
  let inArmE := (ldScr 3 u1 ++ [.const u4 1]) ++ iteCode (.eq u1 u4) inE2 inT1 (oB + 9)
  let inArmT := emitCPack [0x12#8, 0x21#8, 0x05#8] (oB + 138) ++ [.const u3 1]
  let tailCode := [.const u4 0] ++ iteCode (.eq u3 u4) (ldScr 1 xA ++ emitCRaw32 (oB + 203)) [] (oB + 199) ++
    ldScr 3 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 3 u1 ++ [.const u4 3]
  obtain ⟨hbTop, hbTail⟩ := blkSplit (oB := oB + 198)
    (by have hB : BlockAt p oB (b1KeyStepBody oB) := by simpa only [oB, Nat.add_assoc] using hbBody_raw
        unfold b1KeyStepBody at hB; simpa only [inArmE, inE2, inT1, inArmT, tailCode, List.append_assoc] using hB :
      BlockAt p oB (((ldScr 3 u1 ++ [.const u4 0]) ++ iteCode (.eq u1 u4) inArmE inArmT (oB + 4)) ++ tailCode))
    (by simp [inArmE, inE2, inT1, inArmT])
  let xs1 := xs ++ u32Fld 0x08#8 ver.toNat
  let xs2 := xs1 ++ ([0x12#8, 0x21#8, 0x05#8] ++ locId.publicKey.bytes.toList)
  let xs3 := xs2 ++ (remId.map fun r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList).getD []
  let xs4 := xs3 ++ ([0x22#8, 0x20#8] ++ keyToBytes32 rk)
  have hfh15 : Fits w (hp + 15) := fits_mono hfh (by omega)
  have hStep0 : ∃ g0, DetB (spec := spec) w M p oB 278
      (fun c => RecOutSt w fp hp m1 q0 isB xs1 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.regs xS = S1 + 32) g0
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs2 c' ∧ KeepNo3 hp c c' ∧ c'.data.mem (hp + 1) = a ∧ c'.data.mem (hp + 3) = 1 ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S1 + 288 ∧ c'.data.regs u1 = 1 ∧ c'.data.regs u4 = 3) 2220 := by
    refine recParam0 fun c0 => ?_
    let P0 : RAMCfg numRegs → Prop := fun c => RecOutSt w fp hp m1 q0 isB xs1 c ∧ KeepScr1 hp c0 c ∧
      c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.regs xS = S1 + 32
    have dTop : ∃ g, DetB (spec := spec) w M p oB 198 P0 g
        (fun _ c2 => RecOutSt w fp hp m1 q0 isB (xs1 ++ [0x12#8, 0x21#8, 0x05#8]) c2 ∧ KeepScr1 hp c0 c2 ∧
          c2.data.mem (hp + 1) = a ∧ c2.data.mem (hp + 3) = 0 ∧ c2.data.regs xS = S1 + 32 ∧ c2.data.regs u3 = 1) 160 :=
      recScrIteT hbTop hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15
        (fun _ ⟨hR, _, _, hs3, _⟩ => ⟨hR, hs3⟩)
        (fun _ _ ⟨_, hscr, hs1, hs3, hxS⟩ hR' hm' hK' =>
          ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
           (hK' xS (by decide) (by decide) (by decide)).trans hxS⟩)
        (fun hbT => by
          obtain ⟨gP, hgP⟩ := emitPackSetU3_det (spec := spec) (M := M) [0x12#8, 0x21#8, 0x05#8] (oB + 138) hbT
            fp hp m1 q0 isB xs1 hw (by decide) hfh
          exact detLiftEx hgP (fun _ h => h.1) (fun _ _ ⟨_, hscr, hs1, hs3, hxS⟩ ⟨hR', hscr', hxS', hu3'⟩ =>
            ⟨hR', keepScr1_trans hscr hscr', (hscr' 1 le_rfl (by decide)).trans hs1,
             (hscr' 3 (by decide) (by decide)).trans hs3, hxS'.trans hxS, hu3'⟩))
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (by simp [inArmE, inE2, inT1]) (by simp [inArmT])
        (by simp [inArmE, inE2, inT1, inArmT]) (by simp [loadPackBytes])
    obtain ⟨gTl, hgTl⟩ := b1KeyStepTail_det (spec := spec) (M := M) oB hbTail fp hp a (S1 + 32) 0 m1 q0 isB
      (xs1 ++ [0x12#8, 0x21#8, 0x05#8]) (some locId.publicKey.bytes.toList)
      (BitCodec.encode remId ++ (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++ tail)))
      hw (by decide) hfh (fun _ h => Option.some.inj h ▸ locId.publicKey.bytes.2)
      (by simpa only [encode_idKey_eq, Option.getD_some] using hsl_loc)
    exact detMonoEx (detSeqEx dTop (detLiftEx hgTl (fun _ ⟨hR, _, hs1, hs3, hxS, hu3⟩ => ⟨hR, hs1, hs3, hxS, hu3⟩)
        (fun _ _ ⟨_, hscr, hs1, _, _, _⟩ ⟨hR3, hK3, hs3_3, hxA3, hxS3, hu1_3, hu4_3⟩ =>
          ⟨by simpa only [xs2, List.append_assoc, Option.getD_some] using hR3,
           (KeepNo3.of_keepScr1 hscr).trans hK3, (hK3 1 le_rfl (by decide) (by decide)).trans hs1,
           hs3_3, hxA3 rfl, by simpa using hxS3, hu1_3, hu4_3⟩)) rfl rfl (by omega))
      (fun _ ⟨⟨hR, hs1, hs3, hxS⟩, hc0⟩ => by subst hc0; exact ⟨hR, keepScr1_refl hp _, hs1, hs3, hxS⟩)
      (fun _ _ _ h => h) le_rfl
  have hStep1 : ∃ g1, DetB (spec := spec) w M p oB 278
      (fun c => RecOutSt w fp hp m1 q0 isB xs2 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 1 ∧
        c.data.regs xA = a ∧ c.data.regs xS = S1 + 288) g1
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs3 c' ∧ KeepNo3 hp c c' ∧ c'.data.mem (hp + 1) = a ∧
        c'.data.mem (hp + 3) = 2 ∧ c'.data.regs xS = S1 + 288 + remBits ∧ c'.data.regs u1 = 2 ∧ c'.data.regs u4 = 3) 2280 := by
    let remOpt32 : Option (List (BitVec 8)) := remId.map (·.publicKey.bytes.toList)
    let remHdr : List (BitVec 8) := if remId.isSome then [0x1a#8, 0x21#8, 0x05#8] else []
    have hf289 : Fits w (S1 + 289) := by have h1 := hsl_rem.1; rw [List.length_append, hrem_len] at h1; exact fits_mono h1 (by omega)
    have hsl_rem_tail : SliceAt w m1 a hp (S1 + 289)
        ((remOpt32.getD []).flatMap BitCodec.encode ++ (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++ tail))) := by
      dsimp only [remOpt32]; cases remId with
      | none => simpa [encode_opt_none, Nat.add_assoc] using hsl_rem.right
      | some r => rw [encode_opt_some, List.append_assoc] at hsl_rem; simpa [encode_idKey_eq, Nat.add_assoc] using hsl_rem.right
    refine recParam0 fun c0 => ?_
    let P1 : RAMCfg numRegs → Prop := fun c => RecOutSt w fp hp m1 q0 isB xs2 c ∧ KeepScr1 hp c0 c ∧
      c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 1 ∧ c.data.regs xA = a ∧ c.data.regs xS = S1 + 288
    let Mid1 : RAMCfg numRegs → Prop := fun c2 => RecOutSt w fp hp m1 q0 isB (xs2 ++ remHdr) c2 ∧ KeepScr1 hp c0 c2 ∧
      c2.data.mem (hp + 1) = a ∧ c2.data.mem (hp + 3) = 1 ∧ c2.data.regs xS = S1 + 289 ∧
      c2.data.regs u3 = (if remOpt32.isSome then 1 else 0)
    have dTop : ∃ g, DetB (spec := spec) w M p oB 198 P1 g (fun _ c2 => Mid1 c2) 220 :=
      recScrIteF hbTop hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15 (by decide)
        (fun _ ⟨hR, _, _, hs3, _, _⟩ => ⟨hR, hs3⟩)
        (fun _ _ ⟨_, hscr, hs1, hs3, hxA, hxS⟩ hR' hm' hK' =>
          ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
           (hK' xA (by decide) (by decide) (by decide)).trans hxA, (hK' xS (by decide) (by decide) (by decide)).trans hxS⟩)
        (fun hbE => recScrIteT (L := 132) (tT := 160) (tB := 166) hbE hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15
          (fun _ ⟨hR, _, _, hs3, _, _⟩ => ⟨hR, hs3⟩)
          (fun _ _ ⟨_, hscr, hs1, hs3, hxA, hxS⟩ hR' hm' hK' =>
            ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
             (hK' xA (by decide) (by decide) (by decide)).trans hxA, (hK' xS (by decide) (by decide) (by decide)).trans hxS⟩)
          (fun hbT1 => by
            obtain ⟨hbRB, hbR1⟩ := blkSplit (oB := oB + 72) (by simpa only [inT1, List.append_assoc] using hbT1 :
              BlockAt p (oB + 63) (rdBitCode ++ ([.const u5 1, .bin .add xS xS u5] ++
                iteCode (.eq u3 u4) (emitCPack [0x1a#8, 0x21#8, 0x05#8] (oB + 75) ++ [.const u3 1]) [.const u3 0] (oB + 74)))) (by simp)
            obtain ⟨hbIncS, hbRemI⟩ := blkSplit (oB := oB + 74) hbR1 (by simp)
            let bTag := remId.isSome
            have hsl_tag : SliceAt w m1 a hp (S1 + 288)
                ([bTag] ++ ((remOpt32.map fun bs => bs.flatMap BitCodec.encode).getD [] ++
                  (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++ tail)))) := by
              dsimp only [bTag, remOpt32]; cases remId with
              | none => simpa [encode_opt_none] using hsl_rem
              | some r => simpa [encode_opt_some, encode_idKey_eq, List.append_assoc] using hsl_rem
            have dRB := detLiftEx (spec := spec) (M := M) (Pre' := P1)
              (Post := fun c => RecOutSt w fp hp m1 q0 isB xs2 c ∧ KeepScr1 hp c0 c ∧ c.data.mem (hp + 1) = a ∧
                c.data.mem (hp + 3) = 1 ∧ c.data.regs xS = S1 + 288 ∧ c.data.regs u3 = bTag.toNat ∧ c.data.regs u4 = 0)
              (rec_rdBit_det (oB + 63) a (S1 + 288) hbRB fp hp m1 q0 isB bTag _ xs2 hw hfh hsl_tag)
              (fun _ ⟨hR, _, _, _, hxA, hxS⟩ => ⟨hR, hxA, hxS⟩)
              (fun _ _ ⟨_, hscr, hs1, hs3, _, hxS⟩ ⟨hR', hm', hK', hu3', hu4'⟩ =>
                ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), (congrFun hm' _).trans hs1,
                 (congrFun hm' _).trans hs3, (hK' xS (by decide)).trans hxS, hu3', hu4'⟩)
            have dInc := detLiftEx (spec := spec) (M := M)
              (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xs2 c ∧ KeepScr1 hp c0 c ∧ c.data.mem (hp + 1) = a ∧
                c.data.mem (hp + 3) = 1 ∧ c.data.regs xS = S1 + 288 ∧ c.data.regs u3 = bTag.toNat ∧ c.data.regs u4 = 0)
              (Post := fun c => RecOutSt w fp hp m1 q0 isB xs2 c ∧ KeepScr1 hp c0 c ∧ c.data.mem (hp + 1) = a ∧
                c.data.mem (hp + 3) = 1 ∧ c.data.regs xS = S1 + 289 ∧ c.data.regs u3 = bTag.toNat ∧ c.data.regs u4 = 0)
              (recAdvXS_det (oB + 72) 1 (S1 + 288) hbIncS fp hp m1 q0 isB xs2 (fits_64 hw (by decide)) hf289)
              (fun _ ⟨hR, _, _, _, hxS, _, _⟩ => ⟨hR, hxS⟩)
              (fun _ _ ⟨_, hscr, hs1, hs3, _, hu3, hu4⟩ ⟨hR', hm', hxS', hK'⟩ =>
                ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
                 hxS', (hK' u3 (by decide) (by decide)).trans hu3, (hK' u4 (by decide) (by decide)).trans hu4⟩)
            have dRem : ∃ g, DetB (spec := spec) w M p (oB + 74) 63
                (fun c => RecOutSt w fp hp m1 q0 isB xs2 c ∧ KeepScr1 hp c0 c ∧ c.data.mem (hp + 1) = a ∧
                  c.data.mem (hp + 3) = 1 ∧ c.data.regs xS = S1 + 289 ∧ c.data.regs u3 = bTag.toNat ∧ c.data.regs u4 = 0)
                g (fun _ c2 => Mid1 c2) 145 := by
              dsimp only [bTag, Mid1, remHdr, remOpt32]
              cases remId with
              | none =>
                exact recIteT hbRemI
                  (PreT := fun c => RecOutSt w fp hp m1 q0 isB xs2 c ∧ KeepScr1 hp c0 c ∧ c.data.mem (hp + 1) = a ∧
                    c.data.mem (hp + 3) = 1 ∧ c.data.regs xS = S1 + 289 ∧ c.data.regs u3 = 0 ∧ c.data.regs u4 = 0)
                  (fun _ _ hc => by simp [condHolds, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2])
                  (fun hbRT => detLiftEx (recConst_det (spec := spec) (M := M) (oB + 136) u3 0 hbRT fp hp m1 q0 isB xs2 (fits_64 hw (by decide)) (by decide))
                    (fun _ h => h.1) (fun _ _ ⟨_, hscr, hs1, hs3, hxS, _, _⟩ ⟨hR', hm', hu3', hK'⟩ =>
                      ⟨by simpa using hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'),
                       (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3, (hK' xS (by decide)).trans hxS, hu3'⟩))
                  (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (by simp) rfl (by simp) (by omega)
              | some r =>
                exact recIteF hbRemI
                  (PreE := fun c => RecOutSt w fp hp m1 q0 isB xs2 c ∧ KeepScr1 hp c0 c ∧ c.data.mem (hp + 1) = a ∧
                    c.data.mem (hp + 3) = 1 ∧ c.data.regs xS = S1 + 289 ∧ c.data.regs u3 = 1 ∧ c.data.regs u4 = 0)
                  (fun _ _ hc => by simp [condHolds, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2])
                  (fun hbRE => by
                    obtain ⟨gRP, hgRP⟩ := emitPackSetU3_det (spec := spec) (M := M) [0x1a#8, 0x21#8, 0x05#8] (oB + 75) hbRE
                      fp hp m1 q0 isB xs2 hw (by decide) hfh
                    exact detLiftEx hgRP (fun _ h => h.1) (fun _ _ ⟨_, hscr, hs1, hs3, hxS, _, _⟩ ⟨hR', hscr', hxS', hu3'⟩ =>
                      ⟨hR', keepScr1_trans hscr hscr', (hscr' 1 le_rfl (by decide)).trans hs1,
                       (hscr' 3 (by decide) (by decide)).trans hs3, hxS'.trans hxS, hu3'⟩))
                  (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
                  (by simp) (by simp) (by simp [loadPackBytes])
            exact detSeqEx (detSeqEx dRB dInc rfl rfl le_rfl) dRem rfl rfl (by omega))
          (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (by simp [inE2]) (by simp [inT1])
          (by simp [inE2, inT1]) (by omega))
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
        (by simp [inArmE, inE2, inT1]) (by simp [inArmE, inE2, inT1, inArmT]; try omega) (by omega)
    obtain ⟨gTl, hgTl⟩ := b1KeyStepTail_det (spec := spec) (M := M) oB hbTail fp hp a (S1 + 289) 1 m1 q0 isB
      (xs2 ++ remHdr) remOpt32 (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++ tail)) hw (by decide) hfh
      (fun _ h => by dsimp only [remOpt32] at h; cases remId with
        | none => simp at h | some r => simp only [Option.map_some, Option.some.injEq] at h; exact h ▸ r.publicKey.bytes.2)
      hsl_rem_tail
    exact detMonoEx (detSeqEx dTop (detLiftEx hgTl (fun _ ⟨hR, _, hs1, hs3, hxS, hu3⟩ => ⟨hR, hs1, hs3, hxS, hu3⟩)
        (fun _ _ ⟨_, hscr, hs1, _, _, _⟩ ⟨hR3, hK3, hs3_3, _, hxS3, hu1_3, hu4_3⟩ => by
          have hxs3 : (xs2 ++ remHdr) ++ remOpt32.getD [] = xs3 := by dsimp only [xs3, remHdr, remOpt32]; cases remId <;> simp [List.append_assoc]
          have hxS3' : (S1 + 289) + (if remOpt32.isSome then 256 else 0) = S1 + 288 + remBits := by dsimp only [remOpt32, remBits]; cases remId <;> simp
          exact ⟨hxs3 ▸ hR3, (KeepNo3.of_keepScr1 hscr).trans hK3, (hK3 1 le_rfl (by decide) (by decide)).trans hs1,
            hs3_3, hxS3.trans hxS3', hu1_3, hu4_3⟩)) rfl rfl (by omega))
      (fun _ ⟨⟨hR, hs1, hs3, hxA, hxS⟩, hc0⟩ => by subst hc0; exact ⟨hR, keepScr1_refl hp _, hs1, hs3, hxA, hxS⟩)
      (fun _ _ _ h => h) le_rfl
  have hStep2 : ∃ g2, DetB (spec := spec) w M p oB 278
      (fun c => RecOutSt w fp hp m1 q0 isB xs3 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 2 ∧ c.data.regs xS = S1 + 288 + remBits) g2
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs4 c' ∧ KeepNo3 hp c c' ∧ c'.data.mem (hp + 1) = a ∧
        c'.data.regs xS = S1 + 288 + remBits + 256 ∧ c'.data.regs u1 = 3 ∧ c'.data.regs u4 = 3) 2220 := by
    refine recParam0 fun c0 => ?_
    let P2 : RAMCfg numRegs → Prop := fun c => RecOutSt w fp hp m1 q0 isB xs3 c ∧ KeepScr1 hp c0 c ∧
      c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 2 ∧ c.data.regs xS = S1 + 288 + remBits
    have dTop : ∃ g, DetB (spec := spec) w M p oB 198 P2 g
        (fun _ c2 => RecOutSt w fp hp m1 q0 isB (xs3 ++ [0x22#8, 0x20#8]) c2 ∧ KeepScr1 hp c0 c2 ∧
          c2.data.mem (hp + 1) = a ∧ c2.data.mem (hp + 3) = 2 ∧ c2.data.regs xS = S1 + 288 + remBits ∧ c2.data.regs u3 = 1) 160 :=
      recScrIteF hbTop hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15 (by decide)
        (fun _ ⟨hR, _, _, hs3, _⟩ => ⟨hR, hs3⟩)
        (fun _ _ ⟨_, hscr, hs1, hs3, hxS⟩ hR' hm' hK' =>
          ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
           (hK' xS (by decide) (by decide) (by decide)).trans hxS⟩)
        (fun hbE => recScrIteF (L := 132) (tB := 150) hbE hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15 (by decide)
          (fun _ ⟨hR, _, _, hs3, _⟩ => ⟨hR, hs3⟩)
          (fun _ _ ⟨_, hscr, hs1, hs3, hxS⟩ hR' hm' hK' =>
            ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
             (hK' xS (by decide) (by decide) (by decide)).trans hxS⟩)
          (fun hbE2 => by
            obtain ⟨gP, hgP⟩ := emitPackSetU3_det (spec := spec) (M := M) [0x22#8, 0x20#8] (oB + 10) hbE2
              fp hp m1 q0 isB xs3 hw (by decide) hfh
            exact detLiftEx hgP (fun _ h => h.1) (fun _ _ ⟨_, hscr, hs1, hs3, hxS⟩ ⟨hR', hscr', hxS', hu3'⟩ =>
              ⟨hR', keepScr1_trans hscr hscr', (hscr' 1 le_rfl (by decide)).trans hs1,
               (hscr' 3 (by decide) (by decide)).trans hs3, hxS'.trans hxS, hu3'⟩))
          (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
          (by simp [inE2]) (by simp [inE2, inT1]) (by simp [loadPackBytes]))
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
        (by simp [inArmE, inE2, inT1]) (by simp [inArmE, inE2, inT1, inArmT]; try omega) (by omega)
    obtain ⟨gTl, hgTl⟩ := b1KeyStepTail_det (spec := spec) (M := M) oB hbTail fp hp a (S1 + 288 + remBits) 2 m1 q0 isB
      (xs3 ++ [0x22#8, 0x20#8]) (some (keyToBytes32 rk)) (BitCodec.encode prevCtr ++ tail) hw (by decide) hfh
      (fun _ h => Option.some.inj h ▸ keyToBytes32_length rk)
      (by simpa only [encode_bv256_keyToBytes32, Option.getD_some] using hsl_rk)
    exact detMonoEx (detSeqEx dTop (detLiftEx hgTl (fun _ ⟨hR, _, hs1, hs3, hxS, hu3⟩ => ⟨hR, hs1, hs3, hxS, hu3⟩)
        (fun _ _ ⟨_, hscr, hs1, _, _, _⟩ ⟨hR3, hK3, _, _, hxS3, hu1_3, hu4_3⟩ =>
          ⟨by simpa only [xs4, List.append_assoc, Option.getD_some] using hR3,
           (KeepNo3.of_keepScr1 hscr).trans hK3, (hK3 1 le_rfl (by decide) (by decide)).trans hs1,
           by simpa using hxS3, hu1_3, hu4_3⟩)) rfl rfl (by omega))
      (fun _ ⟨⟨hR, hs1, hs3, hxS⟩, hc0⟩ => by subst hc0; exact ⟨hR, keepScr1_refl hp _, hs1, hs3, hxS⟩)
      (fun _ _ _ h => h) le_rfl
  obtain ⟨gF1, hgF1⟩ := emitReadU32Fld_det (spec := spec) (M := M) 0x08#8 o hbF1 fp hp a S1 ver
    (BitCodec.encode locId ++ (BitCodec.encode remId ++ (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++ tail)))) m1 q0 isB xs hw hsl hfh
  obtain ⟨g0, hg0⟩ := hStep0; obtain ⟨g1, hg1⟩ := hStep1; obtain ⟨g2, hg2⟩ := hStep2
  obtain ⟨hbI1, hbI2⟩ := blkSplit (oB := o + 96) hbInit (by simp)
  have hL1 := recLdScr_det (spec := spec) (M := M) (o + 377) 1 xA hbLd1 fp hp m1 q0 isB xs4 hw (by decide) (by decide) (by decide) hfh15
  obtain ⟨gF5, hgF5⟩ := emitReadU32Fld_det (spec := spec) (M := M) 0x28#8 (o + 380) hbF5 fp hp a
    (S1 + 288 + remBits + 256) prevCtr tail m1 q0 isB xs4 hw hsl_prev hfh
  refine recParam0 fun c0 => ?_
  let L0 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs1 c ∧ KeepNo3 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.regs xS = S1 + 32 ∧ c.data.regs u1 = 0 ∧ c.data.regs u4 = 3
  let L1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs2 c ∧ KeepNo3 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 1 ∧ c.data.regs xA = a ∧ c.data.regs xS = S1 + 288 ∧ c.data.regs u1 = 1 ∧ c.data.regs u4 = 3
  let L2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs3 c ∧ KeepNo3 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 2 ∧ c.data.regs xS = S1 + 288 + remBits ∧ c.data.regs u1 = 2 ∧ c.data.regs u4 = 3
  let L3 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs4 c ∧ KeepNo3 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.regs xS = S1 + 288 + remBits + 256 ∧ c.data.regs u1 = 3 ∧ c.data.regs u4 = 3
  have dF1 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c => (RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem (hp + 1) = a ∧ c.data.regs xA = a ∧ c.data.regs xS = S1) ∧ c = c0)
    (Post := fun c1 => RecOutSt w fp hp m1 q0 isB xs1 c1 ∧ KeepNo3 hp c0 c1 ∧ c1.data.mem (hp + 1) = a ∧ c1.data.regs xS = S1 + 32)
    hgF1 (fun _ h => h.1) (fun _ _ ⟨⟨_, hs1, _, _⟩, hc0⟩ ⟨hR1, hscr1, _, hxS1⟩ => by
      subst hc0; exact ⟨hR1, KeepNo3.of_keepScr1 hscr1, (hscr1 1 le_rfl (by decide)).trans hs1, hxS1⟩)
  have dInit := detSeqEx
    (detLiftEx (spec := spec) (M := M)
      (Pre' := fun c1 => RecOutSt w fp hp m1 q0 isB xs1 c1 ∧ KeepNo3 hp c0 c1 ∧ c1.data.mem (hp + 1) = a ∧ c1.data.regs xS = S1 + 32)
      (Post := fun c => RecOutSt w fp hp m1 q0 isB xs1 c ∧ KeepNo3 hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.regs xS = S1 + 32 ∧ c.data.regs u1 = 0)
      (recConstStScr_det (o + 92) 3 u1 0 hbI1 fp hp m1 q0 isB xs1 hw (by decide) (by decide) (fits_64 hw (by decide)) (by decide) (by decide) hfh15)
      (fun _ h => h.1) (fun _ _ ⟨_, hK0, hs1, hxS⟩ ⟨hR', hm', hu1', hK'⟩ =>
        ⟨hR', hK0.trans (keepNo3_upd3 hm'), (keepNo3_upd3 hm' 1 le_rfl (by decide) (by decide)).trans hs1,
         by rw [hm', Function.update_self], (hK' xS (by decide) (by decide)).trans hxS, hu1'⟩))
    (detLiftEx (spec := spec) (M := M)
      (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xs1 c ∧ KeepNo3 hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.regs xS = S1 + 32 ∧ c.data.regs u1 = 0)
      (Post := L0)
      (recConst_det (o + 96) u4 3 hbI2 fp hp m1 q0 isB xs1 (fits_64 hw (by decide)) (by decide))
      (fun _ h => h.1) (fun _ _ ⟨_, hK0, hs1, hs3, hxS, hu1⟩ ⟨hR', hm', hu4', hK'⟩ =>
        ⟨hR', hK0.trans (keepNo3_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
         (hK' xS (by decide)).trans hxS, (hK' u1 (by decide)).trans hu1, hu4'⟩)) rfl rfl le_rfl
  obtain ⟨_, hgD3⟩ := det_loop_done (spec := spec) (M := M) (p := p) (o := o + 97) (lb := 278) (.eq u1 u4) L3 hbrL
    (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ hc => by simp [condHolds, hc.2.2.2.2.1, hc.2.2.2.2.2])
  obtain ⟨_, hgS23⟩ := det_loop_step (spec := spec) (M := M) (p := p) (o := o + 97) (lb := 278) (.eq u1 u4) L2 L3 L3 hbrL hjL
    (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
    (fun _ _ hc => by simp [condHolds, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2])
    (hg2.mono' (Pre' := L2) (Q' := fun _ c => L3 c) (fun _ ⟨hR, _, hs1, hs3, hxS, _, _⟩ => ⟨hR, hs1, hs3, hxS⟩)
      (fun _ _ ⟨_, hK0, _, _, _, _, _⟩ ⟨hR', hK', hs1', hxS', hu1', hu4'⟩ => ⟨hR', hK0.trans hK', hs1', hxS', hu1', hu4'⟩) le_rfl) hgD3
  obtain ⟨_, hgS12⟩ := det_loop_step (spec := spec) (M := M) (p := p) (o := o + 97) (lb := 278) (.eq u1 u4) L1 L2 L3 hbrL hjL
    (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
    (fun _ _ hc => by simp [condHolds, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2])
    (hg1.mono' (Pre' := L1) (Q' := fun _ c => L2 c) (fun _ ⟨hR, _, hs1, hs3, hxA, hxS, _, _⟩ => ⟨hR, hs1, hs3, hxA, hxS⟩)
      (fun _ _ ⟨_, hK0, _, _, _, _, _, _⟩ ⟨hR', hK', hs1', hs3', hxS', hu1', hu4'⟩ => ⟨hR', hK0.trans hK', hs1', hs3', hxS', hu1', hu4'⟩) le_rfl) hgS23
  have dLoop := det_loop_step (spec := spec) (M := M) (p := p) (o := o + 97) (lb := 278) (.eq u1 u4) L0 L1 L3 hbrL hjL
    (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
    (fun _ _ hc => by simp [condHolds, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2])
    (hg0.mono' (Pre' := L0) (Q' := fun _ c => L1 c) (fun _ ⟨hR, _, hs1, hs3, hxS, _, _⟩ => ⟨hR, hs1, hs3, hxS⟩)
      (fun _ _ ⟨_, hK0, _, _, _, _, _⟩ ⟨hR', hK', hs1', hs3', hxA', hxS', hu1', hu4'⟩ => ⟨hR', hK0.trans hK', hs1', hs3', hxA', hxS', hu1', hu4'⟩) le_rfl) hgS12
  have dLd := detLiftEx (spec := spec) (M := M) (Pre' := L3)
    (Post := fun c4 => RecOutSt w fp hp m1 q0 isB xs4 c4 ∧ KeepNo3 hp c0 c4 ∧ c4.data.mem (hp + 1) = a ∧ c4.data.regs xA = a ∧ c4.data.regs xS = S1 + 288 + remBits + 256)
    hL1 (fun _ h => h.1) (fun _ _ ⟨_, hK0, hs1, hxS, _, _⟩ ⟨hR4, hm4, hxA4, hK4⟩ =>
      ⟨hR4, hK0.trans (keepNo3_of_mem_eq hm4), (congrFun hm4 _).trans hs1, hxA4.trans hs1, (hK4 xS (by decide) (by decide)).trans hxS⟩)
  have dF5 := detLiftEx (spec := spec) (M := M)
    (Pre' := fun c4 => RecOutSt w fp hp m1 q0 isB xs4 c4 ∧ KeepNo3 hp c0 c4 ∧ c4.data.mem (hp + 1) = a ∧ c4.data.regs xA = a ∧ c4.data.regs xS = S1 + 288 + remBits + 256)
    (Post := fun c' => RecOutSt w fp hp m1 q0 isB (xs ++ outB1) c' ∧ KeepNo3 hp c0 c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S1 + 288 + remBits + 288)
    hgF5 (fun _ ⟨hR, _, hs1, hxA, hxS⟩ => ⟨hR, hs1, hxA, hxS⟩)
    (fun _ _ ⟨_, hK0, _, _, _⟩ ⟨hR5, hscr5, hxA5, hxS5⟩ =>
      ⟨by simpa only [outB1, xs1, xs2, xs3, xs4, List.append_assoc] using hR5,
       hK0.trans (KeepNo3.of_keepScr1 hscr5), hxA5, by omega⟩)
  exact detSeqEx (detSeqEx (detSeqEx (detSeqEx dF1 dInit rfl rfl le_rfl) dLoop rfl rfl le_rfl) dLd rfl rfl le_rfl) dF5 rfl rfl (by omega)

/-- Shared lifter for pure `xA ↦ u3` length routines (`u32FldLen`, `lebLen`, `i32FldLen`). -/
private theorem recLiftPureLen {o l t u res : Nat} {fp hp : Nat} {m1 : Nat → Nat} {q0 : Nat}
    {isB : Bool} {xs : List (BitVec 8)}
    (h : ∀ (mc : Nat → Nat) (rs : Fin numRegs → Nat), ∃ g, DetB (spec := spec) w M p o l
      (fun c => c.queries = q0 ∧ c.data.mem = mc ∧ c.data.regs xA = u ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.mem = mc ∧ c'.data.regs u3 = res ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i) t) :
    ∃ g, DetB (spec := spec) w M p o l
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.regs xA = u) g
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = res ∧ ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) t :=
  det_param' _ (fun c => (c.data.mem, c.data.regs))
    (fun ⟨mc, rs⟩ c => (RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.regs xA = u) ∧ c.data.mem = mc ∧ c.data.regs = rs)
    _ (fun _ hc => ⟨hc, rfl, rfl⟩) fun ⟨mc, rs⟩ =>
    let ⟨g, hg⟩ := h mc rs
    ⟨g, hg.mono' (fun _ ⟨⟨hR, hxA⟩, hmc, hrs⟩ => ⟨hR.1.1, hmc, hxA, fun i _ _ => congrFun hrs i⟩)
      (fun _ _ ⟨⟨hR, _⟩, hmc0, hrs0⟩ ⟨hq, hmc', hu3, hrs'⟩ =>
        ⟨recOutSt_preserve_mem hR (hq.trans hR.1.1.symm) (hmc'.trans hmc0.symm)
          (fun i hi => (hrs' i hi.lt11 (by rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (congrFun hrs0 i).symm),
         hmc'.trans hmc0.symm, hu3, fun i hi hne => (hrs' i hi hne).trans (congrFun hrs0 i).symm⟩) le_rfl⟩

/-- `u32FldLenCode` lifted to `RecOutSt` (`16` instrs, `75` steps). -/
theorem rec_u32FldLen_det (o : Nat) (hb : BlockAt p o (u32FldLenCode o))
    (fp hp u : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hu : u < 2 ^ 32) :
    ∃ g, DetB (spec := spec) w M p o 16
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.regs xA = u) g
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs u3 = u32FldLen u ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 75 :=
  recLiftPureLen fun mc rs => u32FldLen_det (spec := spec) (M := M) o hb u mc rs q0 hw hu

/-- `lebLenCode` lifted to `RecOutSt` (`10` instrs, `65` steps). -/
theorem rec_lebLen_det (o : Nat) (hb : BlockAt p o (lebLenCode o))
    (fp hp n : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hn : n < 2 ^ 64) :
    ∃ g, DetB (spec := spec) w M p o 10
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.regs xA = n) g
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs u3 = lebLen n ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 65 :=
  recLiftPureLen fun mc rs => lebLen_det (spec := spec) (M := M) o hb n mc rs q0 hw hn

/-- `i32FldLenCode` lifted to `RecOutSt` (`27` instrs, `90` steps). -/
theorem rec_i32FldLen_det (o : Nat) (hb : BlockAt p o (i32FldLenCode o))
    (fp hp u : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hu : u < 2 ^ 32) :
    ∃ g, DetB (spec := spec) w M p o 27
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.regs xA = u) g
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs u3 = i32FldLen u ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 90 :=
  recLiftPureLen fun mc rs => i32FldLen_det (spec := spec) (M := M) o hb u mc rs q0 hw hu

/-- Emit `[0x1a, 34 + u32FldLen ck.index] ++ u32Fld 0x08 ck.index` from `(s1, xS)` and set `s2 := 2`,
preserving `xS` (`169` instructions, `540` steps). -/
theorem emitChainKeyHdr_det (oH : Nat) (hb : BlockAt p oH (emitChainKeyHdr oH))
    (fp hp a S0 : Nat) (ck : ChainKey) (rest : List Bool) (m1 : Nat → Nat) (q0 : Nat)
    (isB : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hsl : SliceAt w m1 a hp S0 (BitCodec.encode ck ++ rest))
    (hfh : Fits w (hp + 108020)) :
    let hdrCk :=
      [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++ u32Fld 0x08#8 ck.index.toNat
    ∃ g, DetB (spec := spec) w M p oH 169
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.regs xA = a ∧ c.data.regs xS = S0)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ hdrCk) c' ∧
        KeepNo2 hp c c' ∧ c'.data.mem (hp + 2) = 2 ∧ c'.data.regs xS = S0)
      540 := by
  have hsl_idx : SliceAt w m1 a hp (S0 + 256) (BitCodec.encode ck.index ++ rest) := by
    rw [encode_chainKey_eq, List.append_assoc] at hsl; simpa [encode_bv_length] using hsl.right
  have hf256 : Fits w (S0 + 256) := fits_mono hsl_idx.1 (by omega)
  have hfh15 : Fits w (hp + 15) := fits_mono hfh (by omega)
  have hck_u32 := u32FldLen_le_6 ck.index.isLt
  obtain ⟨hbPk0, hbs1⟩ := blkSplit (oB := oH + 6)
    (by unfold emitChainKeyHdr peekCkIdxCode at hb; simpa only [List.append_assoc] using hb :
      BlockAt p oH (([.copy xE xS] ++ const256 u5 ++ [.bin .add xS xS u5]) ++
        (rdKCode 4 8 ++ (([.copy xS xE] ++ stScr 2 u3 ++ [.copy xA u3]) ++
          (u32FldLenCode (oH + 38) ++ (emitCTagDynLen 0x1a#8 34 (oH + 54) ++
            (emitScrU32FldCode 2 0x08#8 (oH + 106) ++ ([.const u1 2] ++ stScr 2 u1)))))))) (by simp)
  obtain ⟨hbPkR, hbs2⟩ := blkSplit (oB := oH + 33) hbs1 (by simp)
  obtain ⟨hbPk2, hbs3⟩ := blkSplit (oB := oH + 38) hbs2 (by simp)
  obtain ⟨hbU, hbs4⟩ := blkSplit (oB := oH + 54) hbs3 (by simp)
  obtain ⟨hbDyn, hbs5⟩ := blkSplit (oB := oH + 106) hbs4 (by simp)
  obtain ⟨hbScr, hbSet2⟩ := blkSplit (oB := oH + 165) hbs5 (by simp)
  let xs1 := xs ++ [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)]
  let xs2 := xs1 ++ u32Fld 0x08#8 ck.index.toNat
  refine recParam0 fun c0 => ?_
  let M0 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepNo2 hp c0 c ∧
    c.data.regs xA = a ∧ c.data.regs xS = S0 + 256 ∧ c.data.regs xE = S0
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepNo2 hp c0 c ∧
    c.data.regs xE = S0 ∧ c.data.regs u3 = ck.index.toNat
  let M2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepNo2 hp c0 c ∧
    c.data.mem (hp + 2) = ck.index.toNat ∧ c.data.regs xA = ck.index.toNat ∧ c.data.regs xS = S0
  let M3 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepNo2 hp c0 c ∧
    c.data.mem (hp + 2) = ck.index.toNat ∧ c.data.regs xS = S0 ∧ c.data.regs u3 = u32FldLen ck.index.toNat
  let M4 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs1 c ∧ KeepNo2 hp c0 c ∧
    c.data.mem (hp + 2) = ck.index.toNat ∧ c.data.regs xS = S0
  let M5 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs2 c ∧ KeepNo2 hp c0 c ∧ c.data.regs xS = S0
  have d0 : ∃ g, DetB (spec := spec) w M p oH 6
      (fun c => (RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0) ∧ c = c0) g
      (fun _ c => M0 c) 6 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ oH hbPk0).mono'
      (fun _ ⟨⟨_, _, hxS⟩, _⟩ => by det_simp [const256, hxS]; exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide), hf256⟩)
      (fun _ _ ⟨⟨hR, hxA, hxS⟩, hc0⟩ _ => by
        subst hc0; exact ⟨recOutSt_regOnly hR (by rfl), KeepNo2.refl hp _, by det_simp [const256, hxA],
          by det_simp [const256, hxS], by det_simp [const256, hxS]⟩) le_rfl⟩
  have d1 := detLiftEx (rec_rd32_det (spec := spec) (M := M) (oH + 6) a (S0 + 256) hbPkR fp hp m1 q0 isB ck.index rest xs hw hfh hsl_idx)
    (Pre' := M0) (Post := M1)
    (fun _ ⟨hR, _, hxA, hxS, _⟩ => ⟨hR, hxA, hxS⟩)
    (fun _ _ ⟨_, hK, _, _, hxE⟩ ⟨hR', hm', hKr', hu3'⟩ => ⟨hR', hK.trans (keepNo2_of_mem_eq hm'), (hKr' xE (by decide)).trans hxE, hu3'⟩)
  have d2 : ∃ g, DetB (spec := spec) w M p (oH + 33) 5 M1 g (fun _ c => M2 c) 5 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oH + 33) hbPk2).mono'
      (fun _ ⟨hR, _, _, _⟩ => by det_simp [stScr, hR.1.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
      (fun c _ ⟨hR, hK, hxE, hu3⟩ _ => by
        have hm : (execs ([.copy xS xE] ++ stScr 2 u3 ++ [.copy xA u3]) c).data.mem = Function.update c.data.mem (hp + 2) ck.index.toNat := by
          det_simp [stScr, hR.1.2.2.1, hu3]
        exact ⟨recOutSt_preserve_upd hR (by decide) (by decide) (by simp [stScr]) hm (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> det_simp [stScr]),
          hK.trans (keepNo2_upd2 hm), by rw [hm, Function.update_self], by det_simp [stScr, hu3], by det_simp [stScr, hxE]⟩) le_rfl⟩
  have d3 := recLiftQ (rec_u32FldLen_det (spec := spec) (M := M) (oH + 38) hbU fp hp ck.index.toNat m1 q0 isB xs hw ck.index.isLt)
    (Pre' := M2) (Post := M3)
    (fun _ ⟨hR, _, _, hxA, _⟩ => ⟨hR, hxA⟩)
    (fun _ _ ⟨_, hK, hs2, _, hxS⟩ ⟨hR', hm', hu3', hrs'⟩ =>
      ⟨hR', hK.trans (keepNo2_of_mem_eq hm'), (congrFun hm' _).trans hs2, (hrs' xS (by decide) (by decide)).trans hxS, hu3'⟩)
  have d4 := recLiftQ (emitCTagDynLen_det (spec := spec) (M := M) 0x1a#8 34 (oH + 54) hbDyn fp hp (u32FldLen ck.index.toNat) m1 q0 isB xs hw (by omega) hfh)
    (Pre' := M3) (Post := M4)
    (fun _ ⟨hR, _, _, _, hu3⟩ => ⟨hR, hu3⟩)
    (fun _ _ ⟨_, hK, hs2, hxS, _⟩ ⟨hR', hscr', hxS'⟩ =>
      ⟨hR', hK.trans (KeepNo2.of_keepScr1 hscr'), (hscr' 2 (by decide) (by decide)).trans hs2, hxS'.trans hxS⟩)
  have d5 := recLiftQ (emitScrU32Fld_det (spec := spec) (M := M) 2 0x08#8 (oH + 106) hbScr fp hp ck.index.toNat m1 q0 isB xs1 hw (by decide) ck.index.isLt hfh)
    (Pre' := M4) (Post := M5)
    (fun _ ⟨hR, _, hs2, _⟩ => ⟨hR, hs2⟩)
    (fun _ _ ⟨_, hK, _, hxS⟩ ⟨hR', hscr', hxS'⟩ => ⟨hR', hK.trans (KeepNo2.of_keepScr1 hscr'), hxS'.trans hxS⟩)
  have d6 := detLiftEx (recConstStScr_det (spec := spec) (M := M) (oH + 165) 2 u1 2 hbSet2 fp hp m1 q0 isB xs2 hw (by decide) (by decide) (fits_64 hw (by decide)) (by decide) (by decide) hfh15)
    (Pre' := M5)
    (Post := fun c => RecOutSt w fp hp m1 q0 isB (xs ++ ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++ u32Fld 0x08#8 ck.index.toNat)) c ∧
      KeepNo2 hp c0 c ∧ c.data.mem (hp + 2) = 2 ∧ c.data.regs xS = S0)
    (fun _ h => h.1) (fun _ _ ⟨_, hK, hxS⟩ ⟨hR', hm', _, hKr'⟩ =>
      ⟨by simpa only [xs2, xs1, List.append_assoc] using hR', hK.trans (keepNo2_upd2 hm'),
       by rw [hm', Function.update_self], (hKr' xS (by decide) (by decide)).trans hxS⟩)
  exact detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx d0 d1 rfl rfl le_rfl) d2 rfl rfl le_rfl) d3 rfl rfl le_rfl) d4 rfl rfl le_rfl) d5 rfl rfl le_rfl) d6 rfl rfl (by omega)

/-- Shared `skCkLoop` specs (`done` for `s2 = 2`, `ck` for `s2 = 1`, `sk_ck` for `s2 = 0`). -/
private theorem skCkLoop_done (oS : Nat) (hb : BlockAt p oS (skCkLoop oS))
    (fp hp a S0 : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8)) :
    ∃ g, DetB (spec := spec) w M p oS 312
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.regs xA = a ∧ c.data.regs xS = S0 ∧
        c.data.regs u1 = 2 ∧ c.data.regs u4 = 2)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs c' ∧
        KeepNo2 hp c c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S0)
      1 := by
  obtain ⟨hbr, _, _⟩ := loop_parts 310 hb
  refine recParam0 fun c0 => detMonoEx
    (recLDone (fp := fp) (hp := hp) (m1 := m1) (q0 := q0) (isB := isB) (xs := xs) (R := fun c => KeepNo2 hp c0 c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0 ∧
      c.data.regs u1 = 2 ∧ c.data.regs u4 = 2) hbr fun _ _ ⟨_, _, _, _, hu1, hu4⟩ => by simp [condHolds, hu1, hu4])
    (fun _ ⟨⟨hR, hxA, hxS, hu1, hu4⟩, hc0⟩ => by subst hc0; exact ⟨hR, KeepNo2.refl hp _, hxA, hxS, hu1, hu4⟩)
    (fun _ _ _ ⟨hR, hK, hxA, hxS, _⟩ => ⟨hR, hK, hxA, hxS⟩) le_rfl

private theorem skCkBody_tail_det (oK : Nat)
    (hb : BlockAt p (oK + 298)
      (ldScr 2 u1 ++ [.const u4 1, .bin .sub u2 u1 u4] ++
        (const32 u5 ++ [.bin .mul u5 u5 u2, .bin .add xS xS u5, .const u4 2])))
    (fp hp a S_mid s2Val : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool)
    (xs : List (BitVec 8)) (hw : 64 ≤ w) (hs2 : s2Val = 1 ∨ s2Val = 2)
    (hfS : Fits w (S_mid + 32 * (s2Val - 1))) (hfh : Fits w (hp + 108020)) :
    DetB (spec := spec) w M p (oK + 298) 12
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem (hp + 2) = s2Val ∧
        c.data.regs xA = a ∧ c.data.regs xS = S_mid)
      (execs (ldScr 2 u1 ++ [.const u4 1, .bin .sub u2 u1 u4] ++
        (const32 u5 ++ [.bin .mul u5 u5 u2, .bin .add xS xS u5, .const u4 2])))
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S_mid + 32 * (s2Val - 1) ∧
        c'.data.regs u1 = s2Val ∧ c'.data.regs u4 = 2)
      12 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oK + 298) hb).mono'
    (fun _ ⟨hR, hs2_c, _, hxS⟩ => by
      have hs2_le : s2Val ≤ 2 := by rcases hs2 with rfl | rfl <;> omega
      det_simp [ldScr, const32, hR.1.2.2.1, hs2_c, hxS]
      exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), fits_64 hw (by omega),
        fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide),
        fits_64 hw (by omega), by simpa [Nat.mul_comm] using hfS, fits_64 hw (by decide)⟩)
    (fun _ _ ⟨hR, hs2_c, hxA, hxS⟩ _ =>
      ⟨recOutSt_regOnly hR (by rfl), rfl, by det_simp [ldScr, const32, hxA],
       by det_simp [ldScr, const32, hR.1.2.2.1, hs2_c, hxS],
       by det_simp [ldScr, const32, hR.1.2.2.1, hs2_c], by det_simp [ldScr, const32]⟩) le_rfl

private theorem skCkLoop_ck (oS : Nat) (hb : BlockAt p oS (skCkLoop oS))
    (fp hp a S0 : Nat) (ck : ChainKey) (rest : List Bool) (m1 : Nat → Nat) (q0 : Nat)
    (isB : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hsl : SliceAt w m1 a hp S0 (BitCodec.encode ck ++ rest))
    (hfh : Fits w (hp + 108020)) :
    let outCk :=
      [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++
        u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key)
    ∃ g, DetB (spec := spec) w M p oS 312
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = 1 ∧
        c.data.regs xA = a ∧ c.data.regs xS = S0 ∧
        c.data.regs u1 = 1 ∧ c.data.regs u4 = 2)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ outCk) c' ∧
        KeepNo2 hp c c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 288)
      2670 := by
  obtain ⟨hbr, hbB_raw, hj⟩ := loop_parts 310 hb
  let oK := oS + 1
  have hfh15 : Fits w (hp + 15) := fits_mono hfh (by omega)
  obtain ⟨hbTop, hbs1⟩ := blkSplit (oB := oK + 179)
    (by have hB : BlockAt p oK (skCkBody oK) := hbB_raw
        unfold skCkBody at hB; simpa only [List.append_assoc] using hB :
      BlockAt p oK (((ldScr 2 u1 ++ [.const u4 0]) ++
        iteCode (.eq u1 u4) (emitChainKeyHdr (oK + 5)) ([.const u1 1] ++ stScr 2 u1) (oK + 4)) ++
        (emitPack2Raw32Code 0x12#8 0x20#8 (oK + 179) ++
          (ldScr 2 u1 ++ [.const u4 1, .bin .sub u2 u1 u4] ++
            (const32 u5 ++ [.bin .mul u5 u5 u2, .bin .add xS xS u5, .const u4 2]))))) (by simp)
  obtain ⟨hbP2, hbTl⟩ := blkSplit (oB := oK + 298) hbs1 (by simp)
  have hsl_key : SliceAt w m1 a hp S0 ((keyToBytes32 ck.key).flatMap BitCodec.encode) := by
    have hk := hsl.left; rw [encode_chainKey_eq] at hk; simpa only [encode_bv256_keyToBytes32] using hk.left
  have hf288 : Fits w (S0 + 288) := by
    have hk := hsl.left.1; rw [encode_chainKey_eq, List.length_append, encode_bv_length, encode_bv_length] at hk; exact hk
  let hdrCk := [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++ u32Fld 0x08#8 ck.index.toNat
  let outCk := hdrCk ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key)
  refine recParam0 fun c0 => ?_
  let S1 (c : RAMCfg numRegs) : Prop := KeepNo2 hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = 1 ∧
    c.data.regs xA = a ∧ c.data.regs xS = S0
  let R1 (c : RAMCfg numRegs) : Prop := S1 c ∧ c.data.regs u1 = 1 ∧ c.data.regs u4 = 2
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB (xs ++ hdrCk) c ∧ KeepNo2 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = 2 ∧ c.data.regs xS = S0
  let M2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB (xs ++ outCk) c ∧ KeepNo2 hp c0 c ∧
    c.data.mem (hp + 2) = 2 ∧ c.data.regs xA = a ∧ c.data.regs xS = S0 + 256
  let R2 (c : RAMCfg numRegs) : Prop := KeepNo2 hp c0 c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0 + 288 ∧
    c.data.regs u1 = 2 ∧ c.data.regs u4 = 2
  have dTop : ∃ g, DetB (spec := spec) w M p oK 179 (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ S1 c) g (fun _ c => M1 c) 546 :=
    recScrIteF (val := 1) (tE := 540) hbTop hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide)
      (by decide) hfh15 (by decide) (fun _ ⟨hR, _, _, hs2, _⟩ => ⟨hR, hs2⟩)
      (fun _ _ ⟨_, hK, hs1, hs2, hxA, hxS⟩ hR' hm' hKr' =>
        ⟨hR', hK.trans (keepNo2_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs2,
         (hKr' xA (by decide) (by decide) (by decide)).trans hxA, (hKr' xS (by decide) (by decide) (by decide)).trans hxS⟩)
      (fun hbHdr => recLiftQ (emitChainKeyHdr_det (spec := spec) (M := M) (oK + 5) hbHdr fp hp a S0 ck rest m1 q0 isB xs hw hsl hfh)
        (fun _ ⟨hR, _, _, _, hxA, hxS⟩ => ⟨hR, hxA, hxS⟩)
        (fun _ _ ⟨_, hK, hs1, _⟩ ⟨hR', hK', hs2', hxS'⟩ =>
          ⟨hR', hK.trans hK', (hK' 1 le_rfl (by decide) (by decide)).trans hs1, hs2', hxS'⟩))
      (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) rfl (by simp) (by omega)
  have dP2 := recLiftQ (emitPack2Raw32_det (spec := spec) (M := M) 0x12#8 0x20#8 (oK + 179) hbP2 fp hp a S0 (keyToBytes32 ck.key) m1 q0 isB (xs ++ hdrCk) hw (keyToBytes32_length ck.key) hsl_key hfh)
    (Pre' := M1) (Post := M2)
    (fun _ ⟨hR, _, hs1, _, hxS⟩ => ⟨hR, hs1, hxS⟩)
    (fun _ _ ⟨_, hK, _, hs2, _⟩ ⟨hR', hscr', hxA', hxS'⟩ =>
      ⟨by simpa only [outCk, List.append_assoc] using hR', hK.trans (KeepNo2.of_keepScr1 hscr'),
       (hscr' 2 (by decide) (by decide)).trans hs2, hxA', hxS'⟩)
  have dTl := detLiftEx (skCkBody_tail_det (spec := spec) (M := M) oK hbTl fp hp a (S0 + 256) 2 m1 q0 isB (xs ++ outCk) hw (.inr rfl) (by simpa using hf288) hfh)
    (Pre' := M2) (Post := fun c => RecOutSt w fp hp m1 q0 isB (xs ++ outCk) c ∧ R2 c)
    (fun _ ⟨hR, _, hs2, hxA, hxS⟩ => ⟨hR, hs2, hxA, hxS⟩)
    (fun _ _ ⟨_, hK, _⟩ ⟨hR', hm', hxA', hxS', hu1', hu4'⟩ => ⟨hR', hK.trans (keepNo2_of_mem_eq hm'), hxA', by simpa using hxS', hu1', hu4'⟩)
  have dBody := detMonoEx (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ R1 c)
    (detSeqEx (detSeqEx dTop dP2 rfl rfl le_rfl) dTl rfl rfl le_rfl)
    (fun _ ⟨hR, hS1, _⟩ => ⟨hR, hS1⟩) (fun _ _ _ h => h) le_rfl
  have dDone := recLiftQ (skCkLoop_done (spec := spec) (M := M) oS hb fp hp a (S0 + 288) m1 q0 isB (xs ++ outCk))
    (Pre' := fun c => RecOutSt w fp hp m1 q0 isB (xs ++ outCk) c ∧ R2 c)
    (Post := fun c => RecOutSt w fp hp m1 q0 isB (xs ++ outCk) c ∧ KeepNo2 hp c0 c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0 + 288)
    (fun _ ⟨hR, _, hxA, hxS, hu1, hu4⟩ => ⟨hR, hxA, hxS, hu1, hu4⟩)
    (fun _ _ ⟨_, hK, _⟩ ⟨hR', hK', hxA', hxS'⟩ => ⟨hR', hK.trans hK', hxA', hxS'⟩)
  exact detMonoEx (recLStep hbr hj (fun _ _ (h : RecOutSt w fp hp m1 q0 isB xs _ ∧ R1 _) => by simp [condHolds, h.2.2.1, h.2.2.2]) dBody dDone)
    (fun _ ⟨⟨hR, hs1, hs2, hxA, hxS, hu1, hu4⟩, hc0⟩ => by subst hc0; exact ⟨hR, ⟨KeepNo2.refl hp _, hs1, hs2, hxA, hxS⟩, hu1, hu4⟩)
    (fun _ _ _ ⟨hR, hK, hxA, hxS⟩ => ⟨by simpa only [outCk, hdrCk, List.append_assoc] using hR, hK, hxA, hxS⟩) (by omega)

private theorem skCkLoop_sk_ck (oS : Nat) (hb : BlockAt p oS (skCkLoop oS))
    (fp hp a S0 : Nat) (sk : PrivateKey) (ck : ChainKey) (rest : List Bool)
    (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hsl : SliceAt w m1 a hp S0 (BitCodec.encode sk ++ (BitCodec.encode ck ++ rest)))
    (hfh : Fits w (hp + 108020)) :
    let outSkCk :=
      ([0x12#8, 0x20#8] ++ sk.bytes.toList) ++
      ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++
        u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key))
    ∃ g, DetB (spec := spec) w M p oS 312
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = 0 ∧
        c.data.regs xS = S0 ∧ c.data.regs u1 = 0 ∧ c.data.regs u4 = 2)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ outSkCk) c' ∧
        KeepNo2 hp c c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 544)
      4900 := by
  obtain ⟨hbr, hbB_raw, hj⟩ := loop_parts 310 hb
  let oK := oS + 1
  have hfh15 : Fits w (hp + 15) := fits_mono hfh (by omega)
  obtain ⟨hbTop, hbs1⟩ := blkSplit (oB := oK + 179)
    (by have hB : BlockAt p oK (skCkBody oK) := hbB_raw
        unfold skCkBody at hB; simpa only [List.append_assoc] using hB :
      BlockAt p oK (((ldScr 2 u1 ++ [.const u4 0]) ++
        iteCode (.eq u1 u4) (emitChainKeyHdr (oK + 5)) ([.const u1 1] ++ stScr 2 u1) (oK + 4)) ++
        (emitPack2Raw32Code 0x12#8 0x20#8 (oK + 179) ++
          (ldScr 2 u1 ++ [.const u4 1, .bin .sub u2 u1 u4] ++
            (const32 u5 ++ [.bin .mul u5 u5 u2, .bin .add xS xS u5, .const u4 2]))))) (by simp)
  obtain ⟨hbP2, hbTl⟩ := blkSplit (oB := oK + 298) hbs1 (by simp)
  have hsl_sk : SliceAt w m1 a hp S0 (sk.bytes.toList.flatMap BitCodec.encode) := by simpa only [encode_privKey_eq] using hsl.left
  have hsl_ck : SliceAt w m1 a hp (S0 + 256) (BitCodec.encode ck ++ rest) := by simpa [encode_privKey_len] using hsl.right
  have hf256 : Fits w (S0 + 256) := fits_mono hsl_ck.1 (by omega)
  let xs1 := xs ++ ([0x12#8, 0x20#8] ++ sk.bytes.toList)
  let outCk := [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++
    u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key)
  refine recParam0 fun c0 => ?_
  let S0p (c : RAMCfg numRegs) : Prop := KeepNo2 hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = 0 ∧ c.data.regs xS = S0
  let R0 (c : RAMCfg numRegs) : Prop := S0p c ∧ c.data.regs u1 = 0 ∧ c.data.regs u4 = 2
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepNo2 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = 1 ∧ c.data.regs xS = S0
  let M2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs1 c ∧ KeepNo2 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = 1 ∧ c.data.regs xA = a ∧ c.data.regs xS = S0 + 256
  let R1 (c : RAMCfg numRegs) : Prop := KeepNo2 hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = 1 ∧
    c.data.regs xA = a ∧ c.data.regs xS = S0 + 256 ∧ c.data.regs u1 = 1 ∧ c.data.regs u4 = 2
  have dTop : ∃ g, DetB (spec := spec) w M p oK 179 (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ S0p c) g (fun _ c => M1 c) 10 :=
    recScrIteT (tT := 4) hbTop hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15
      (fun _ ⟨hR, _, _, hs2, _⟩ => ⟨hR, hs2⟩)
      (fun _ _ ⟨_, hK, hs1, hs2, hxS⟩ hR' hm' hKr' =>
        ⟨hR', hK.trans (keepNo2_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs2,
         (hKr' xS (by decide) (by decide) (by decide)).trans hxS⟩)
      (fun hbSet1 => detLiftEx (recConstStScr_det (spec := spec) (M := M) (oK + 175) 2 u1 1 hbSet1 fp hp m1 q0 isB xs hw (by decide) (by decide)
          (fits_64 hw (by decide)) (by decide) (by decide) hfh15)
        (fun _ h => h.1) (fun _ _ ⟨_, hK, hs1, _, hxS⟩ ⟨hR', hm', _, hKr'⟩ =>
          ⟨hR', hK.trans (keepNo2_upd2 hm'), (keepNo2_upd2 hm' 1 le_rfl (by decide) (by decide)).trans hs1,
           by rw [hm', Function.update_self], (hKr' xS (by decide) (by decide)).trans hxS⟩))
      (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (by simp) rfl (by simp) (by omega)
  have dP2 := recLiftQ (emitPack2Raw32_det (spec := spec) (M := M) 0x12#8 0x20#8 (oK + 179) hbP2 fp hp a S0 sk.bytes.toList m1 q0 isB xs hw sk.bytes.2 hsl_sk hfh)
    (Pre' := M1) (Post := M2)
    (fun _ ⟨hR, _, hs1, _, hxS⟩ => ⟨hR, hs1, hxS⟩)
    (fun _ _ ⟨_, hK, hs1, hs2, _⟩ ⟨hR', hscr', hxA', hxS'⟩ =>
      ⟨hR', hK.trans (KeepNo2.of_keepScr1 hscr'), (hscr' 1 le_rfl (by decide)).trans hs1,
       (hscr' 2 (by decide) (by decide)).trans hs2, hxA', hxS'⟩)
  have dTl := detLiftEx (skCkBody_tail_det (spec := spec) (M := M) oK hbTl fp hp a (S0 + 256) 1 m1 q0 isB xs1 hw (.inl rfl) (by simpa using hf256) hfh)
    (Pre' := M2) (Post := fun c => RecOutSt w fp hp m1 q0 isB xs1 c ∧ R1 c)
    (fun _ ⟨hR, _, _, hs2, hxA, hxS⟩ => ⟨hR, hs2, hxA, hxS⟩)
    (fun _ _ ⟨_, hK, hs1, hs2, _⟩ ⟨hR', hm', hxA', hxS', hu1', hu4'⟩ =>
      ⟨hR', hK.trans (keepNo2_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs2, hxA', by simpa using hxS', hu1', hu4'⟩)
  have dBody := detMonoEx (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ R0 c)
    (detSeqEx (detSeqEx dTop dP2 rfl rfl le_rfl) dTl rfl rfl le_rfl)
    (fun _ ⟨hR, hS0, _⟩ => ⟨hR, hS0⟩) (fun _ _ _ h => h) le_rfl
  have dCk := recLiftQ (skCkLoop_ck (spec := spec) (M := M) oS hb fp hp a (S0 + 256) ck rest m1 q0 isB xs1 hw hsl_ck hfh)
    (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xs1 c ∧ R1 c)
    (Post := fun c => RecOutSt w fp hp m1 q0 isB (xs1 ++ outCk) c ∧ KeepNo2 hp c0 c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0 + 544)
    (fun _ ⟨hR, _, hs1, hs2, hxA, hxS, hu1, hu4⟩ => ⟨hR, hs1, hs2, hxA, hxS, hu1, hu4⟩)
    (fun _ _ ⟨_, hK, _⟩ ⟨hR', hK', hxA', hxS'⟩ => ⟨hR', hK.trans hK', hxA', by omega⟩)
  exact detMonoEx (recLStep hbr hj (fun _ _ (h : RecOutSt w fp hp m1 q0 isB xs _ ∧ R0 _) => by simp [condHolds, h.2.2.1, h.2.2.2]) dBody dCk)
    (fun _ ⟨⟨hR, hs1, hs2, hxS, hu1, hu4⟩, hc0⟩ => by subst hc0; exact ⟨hR, ⟨KeepNo2.refl hp _, hs1, hs2, hxS⟩, hu1, hu4⟩)
    (fun _ _ _ ⟨hR, hK, hxA, hxS⟩ => ⟨by simpa only [xs1, outCk, List.append_assoc] using hR, hK, hxA, hxS⟩) (by omega)

/-- `mkEmitLoop` single-iteration body spec (`332` instrs). -/
private theorem mkEmitBody_det (oB : Nat) (hb : BlockAt p oB (mkEmitBody oB))
    (fp hp a q S : Nat) (mk : MessageKeyGenerator) (mks : List MessageKeyGenerator)
    (tail : List Bool) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hq_lt : q + 2 ≤ hp)
    (hq0_eq : m1 q = (mkWireBody mk).length)
    (hq1_eq : m1 (q + 1) = mk.seed.length)
    (hsl : SliceAt w m1 a hp S (BitCodec.encode (mk :: mks) ++ tail)) :
    let outMk := lenFld 0x22#8 (mkWireBody mk)
    let S_next := S + 1 + (BitCodec.encode mk).length
    ∃ g, DetB (spec := spec) w M p oB 332
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 6) = q ∧
        c.data.regs xA = a ∧ c.data.regs xS = S)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ outMk) c' ∧
        KeepNo26 hp c c' ∧
        c'.data.mem (hp + 1) = a ∧ c'.data.mem (hp + 6) = q + 2 ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S_next ∧
        c'.data.regs u3 = (if mks.isEmpty then 0 else 1) ∧ c'.data.regs u4 = 0)
      (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outMk).length)) + 1545) := by
  rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl
  have hsl_mk_rest : SliceAt w m1 a hp (S + 1) (BitCodec.encode mk ++ (BitCodec.encode mks ++ tail)) := by
    simpa [List.length_singleton] using hsl.right
  have hsl_mks := hsl_mk_rest.right
  have hmk_enc_len : (BitCodec.encode mk).length = 9 * mk.seed.length + 33 := by
    rw [encode_messageKey_eq, List.length_append, List.length_append, fl_length, List.length_singleton, encode_bv_length]
  have hsl_seed_ctr : SliceAt w m1 a hp (S + 1) ((fl mk.seed ++ [false]) ++ (BitCodec.encode mk.counter ++ (BitCodec.encode mks ++ tail))) := by
    rw [encode_messageKey_eq, List.append_assoc] at hsl_mk_rest; exact hsl_mk_rest
  have hsl_seed := hsl_seed_ctr.left
  have hsl_ctr : SliceAt w m1 a hp ((S + 1) + (9 * mk.seed.length + 1)) (BitCodec.encode mk.counter ++ (BitCodec.encode mks ++ tail)) := by
    simpa [fl_length, List.length_append, List.length_singleton] using hsl_seed_ctr.right
  let p1 := [.const u5 1, .bin .add xS xS u5] ++ (stScr 2 xS ++ (ldScr 6 u1 ++ [.load xA u1]))
  let p2a := ldScr 6 u1 ++ [.const u5 1, .bin .add u1 u1 u5, .load u2 u1, .const u4 9, .bin .mul u2 u2 u4,
    .bin .add u2 u2 u5, .bin .add xS xS u2] ++ ldScr 1 xA
  let p3 := ldScr 6 u1 ++ [.const u5 1, .bin .add u1 u1 u5, .load xA u1, .const u1 0]
  let p4 := ldScr 2 xS ++ (ldScr 6 u1 ++ ([.const u5 1, .bin .add u2 u1 u5, .load u2 u2, .const u5 2, .bin .add u1 u1 u5] ++
    (stScr 6 u1 ++ ([.const u4 9, .bin .mul u2 u2 u4] ++ (constByte u3 33#8 ++ ([.bin .add u2 u2 u3, .bin .add xS xS u2] ++ ldScr 1 xA))))))
  obtain ⟨hbP1, hbs1⟩ := blkSplit (oB := oB + 9)
    (by unfold mkEmitBody at hb; simpa only [p1, p2a, p3, p4, List.append_assoc] using hb :
      BlockAt p oB (p1 ++ (emitCLenHdr 0x22#8 (oB + 9) ++ (p2a ++ (rdKCode 4 8 ++ ([.copy xA u3] ++
        (emitCU32C 0x08#8 (oB + 112) ++ (p3 ++ (iteCode (.eq xA u1) (mkSeedArm (oB + 176)) [] (oB + 175) ++ (p4 ++ rdBitCode)))))))))) (by simp [p1])
  obtain ⟨hbH22, hbs2⟩ := blkSplit (oB := oB + 71) hbs1 (by simp)
  obtain ⟨hbP2a, hbs3⟩ := blkSplit (oB := oB + 84) hbs2 (by simp [p2a])
  obtain ⟨hbRdCtr, hbs4⟩ := blkSplit (oB := oB + 111) hbs3 (by simp)
  obtain ⟨hbCpCtr, hbs5⟩ := blkSplit (oB := oB + 112) hbs4 (by simp)
  obtain ⟨hbE08, hbs6⟩ := blkSplit (oB := oB + 168) hbs5 (by simp)
  obtain ⟨hbP3, hbs7⟩ := blkSplit (oB := oB + 175) hbs6 (by simp [p3])
  obtain ⟨hbSeedI, hbs8⟩ := blkSplit (oB := oB + 297) hbs7 (by simp)
  obtain ⟨hbP4, hbEndBit⟩ := blkSplit (oB := oB + 323) hbs8 (by simp [p4])
  have hf_q1 : Fits w (q + 1) := fits_mono hfh (by omega)
  have hf_q2 : Fits w (q + 2) := fits_mono hfh (by omega)
  have hf_S_end : Fits w ((S + 1) + (9 * mk.seed.length + 33)) := by
    have h1 := hsl_mks.1; rw [hmk_enc_len] at h1; exact fits_mono h1 (by omega)
  let xs1 := xs ++ (0x22#8 :: leb ((mkWireBody mk).length % 2 ^ 64))
  let xs2 := xs1 ++ u32Fld 0x08#8 mk.counter.toNat
  let xs3 := xs2 ++ bytesFld 0x2a#8 mk.seed
  have houtMk_eq : xs3 = xs ++ lenFld 0x22#8 (mkWireBody mk) := by simp [xs3, xs2, xs1, lenFld, mkWireBody, List.append_assoc]
  have hrem2_le : recCapBytes - xs2.length ≤ recCapBytes - xs.length := by simp only [xs2, xs1, List.length_append]; omega
  let bNext := !mks.isEmpty
  have hbNext_val : bNext.toNat = (if mks.isEmpty then 0 else 1) := by dsimp only [bNext]; cases mks <;> rfl
  have hsl_next_bit : SliceAt w m1 a hp (S + 1 + (BitCodec.encode mk).length)
      ([bNext] ++ match mks with | [] => tail | mk' :: mks' => BitCodec.encode mk' ++ (BitCodec.encode mks' ++ tail)) := by
    dsimp only [bNext]; cases mks with | nil => simpa [encode_list_nil] using hsl_mks | cons _ _ => simpa [encode_list_cons, List.append_assoc] using hsl_mks
  refine recParam0 fun c0 => ?_
  let K (c : RAMCfg numRegs) : Prop := KeepNo26 hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = S + 1 ∧ c.data.mem (hp + 6) = q
  have hKS : ∀ {c c' : RAMCfg numRegs}, K c → KeepScr1 hp c c' → K c' := fun ⟨hK, hs1, hs2, hs6⟩ hscr =>
    ⟨hK.trans (KeepNo26.of_keepScr1 hscr), (hscr 1 le_rfl (by decide)).trans hs1,
     (hscr 2 (by decide) (by decide)).trans hs2, (hscr 6 (by decide) (by decide)).trans hs6⟩
  have hKM : ∀ {c c' : RAMCfg numRegs}, K c → c'.data.mem = c.data.mem → K c' := fun hK hm => hKS hK (keepScr1_of_mem_eq hm)
  let A1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ K c ∧ c.data.regs xA = (mkWireBody mk).length ∧ c.data.regs xS = S + 1
  let A2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs1 c ∧ K c ∧ c.data.regs xS = S + 1
  let A3 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs1 c ∧ K c ∧ c.data.regs xA = a ∧ c.data.regs xS = (S + 1) + (9 * mk.seed.length + 1)
  let A4 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs1 c ∧ K c ∧ c.data.regs u3 = mk.counter.toNat
  let A5 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs1 c ∧ K c ∧ c.data.regs xA = mk.counter.toNat
  let A9 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs3 c ∧ KeepNo26 hp c0 c ∧ c.data.mem (hp + 1) = a ∧
    c.data.mem (hp + 6) = q + 2 ∧ c.data.regs xA = a ∧ c.data.regs xS = S + 1 + (BitCodec.encode mk).length
  have d1 : ∃ g, DetB (spec := spec) w M p oB 9
      (fun c => (RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S) ∧ c = c0) g
      (fun _ c => A1 c) 9 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ oB hbP1).mono'
      (fun _ ⟨⟨hR, _, hs6, _, hxS⟩, _⟩ => by
        det_simp [p1, stScr, ldScr, hR.1.2.2.1, hs6, hxS, show hp + 6 ≠ hp + 2 by omega]
        exact ⟨fits_64 hw (by decide), fits_mono hf_S_end (by omega), fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
      (fun c _ ⟨⟨hR, hs1, hs6, _, hxS⟩, hc0⟩ _ => by
        subst hc0; have hmq : c.data.mem q = (mkWireBody mk).length := (hR.1.2.2.2.2.2.2.2.2.1 q (by omega)).trans hq0_eq
        have hm : (execs p1 c).data.mem = Function.update c.data.mem (hp + 2) (S + 1) := by det_simp [p1, stScr, ldScr, hR.1.2.2.1, hxS]
        have hKC := keepNo26_upd (c := c) (c' := execs p1 c) (.inl rfl) hm
        exact ⟨recOutSt_preserve_upd hR (by decide) (by decide) (by simp [p1, stScr, ldScr]) hm (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> det_simp [p1, stScr, ldScr]),
          ⟨hKC, (hKC 1 le_rfl (by decide) (by decide) (by decide)).trans hs1, by rw [hm, Function.update_self], by rw [hm, Function.update_of_ne (by omega)]; exact hs6⟩,
          by det_simp [p1, stScr, ldScr, hR.1.2.2.1, hs6, hmq, show hp + 6 ≠ hp + 2 by omega, show q ≠ hp + 2 by omega],
          by det_simp [p1, stScr, ldScr, hxS]⟩) le_rfl⟩
  have d2 := recLiftQ (emitCLenHdr_det (spec := spec) (M := M) 0x22#8 (oB + 9) hbH22 fp hp (mkWireBody mk).length m1 q0 isB xs hw hfh)
    (Pre' := A1) (Post := A2)
    (fun _ ⟨hR, _, hxA, _⟩ => ⟨hR, hxA⟩) (fun _ _ ⟨_, hK, _, hxS⟩ ⟨hR', hscr', hxS'⟩ => ⟨hR', hKS hK hscr', hxS'.trans hxS⟩)
  have d3 : ∃ g, DetB (spec := spec) w M p (oB + 71) 13 A2 g (fun _ c => A3 c) 13 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oB + 71) hbP2a).mono'
      (fun c ⟨hR, ⟨_, _, _, hs6⟩, hxS⟩ => by
        have hmq1 : c.data.mem (q + 1) = mk.seed.length := (hR.1.2.2.2.2.2.2.2.2.1 (q + 1) (by omega)).trans hq1_eq
        det_simp [p2a, ldScr, hR.1.2.2.1, hs6, hmq1, hxS]
        exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), hf_q1, fits_64 hw (by decide),
          fits_mono hf_S_end (by omega), fits_mono hf_S_end (by omega), fits_mono hf_S_end (by omega), fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
      (fun c _ ⟨hR, hK, hxS⟩ _ => by
        have hmq1 : c.data.mem (q + 1) = mk.seed.length := (hR.1.2.2.2.2.2.2.2.2.1 (q + 1) (by omega)).trans hq1_eq
        exact ⟨recOutSt_regOnly hR (by rfl), hK, by det_simp [p2a, ldScr, hR.1.2.2.1, hK.2.1],
          by det_simp [p2a, ldScr, hR.1.2.2.1, hK.2.2.2, hmq1, hxS]; omega⟩) le_rfl⟩
  have d4 := detLiftEx (rec_rd32_det (spec := spec) (M := M) (oB + 84) a ((S + 1) + (9 * mk.seed.length + 1)) hbRdCtr fp hp m1 q0 isB mk.counter (BitCodec.encode mks ++ tail) xs1 hw hfh hsl_ctr)
    (Pre' := A3) (Post := A4)
    (fun _ ⟨hR, _, hxA, hxS⟩ => ⟨hR, hxA, hxS⟩) (fun _ _ ⟨_, hK, _⟩ ⟨hR', hm', _, hu3'⟩ => ⟨hR', hKM hK hm', hu3'⟩)
  have d5 : ∃ g, DetB (spec := spec) w M p (oB + 111) 1 A4 g (fun _ c => A5 c) 1 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oB + 111) hbCpCtr).mono'
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ ⟨hR, hK, hu3⟩ _ => ⟨recOutSt_regOnly hR (by rfl), hK, by det_simp [hu3]⟩) le_rfl⟩
  have d6 := recLiftQ (emitCU32C_det (spec := spec) (M := M) 0x08#8 (oB + 112) hbE08 fp hp mk.counter.toNat m1 q0 isB xs1 hw mk.counter.isLt hfh)
    (Pre' := A5) (Post := fun c => RecOutSt w fp hp m1 q0 isB xs2 c ∧ K c)
    (fun _ ⟨hR, _, hxA⟩ => ⟨hR, hxA⟩) (fun _ _ ⟨_, hK, _⟩ ⟨hR', hscr', _⟩ => ⟨hR', hKS hK hscr'⟩)
  let P8 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs2 c ∧ K c ∧ c.data.regs xA = mk.seed.length ∧ c.data.regs u1 = 0
  have d7 : ∃ g, DetB (spec := spec) w M p (oB + 168) 7 (fun c => RecOutSt w fp hp m1 q0 isB xs2 c ∧ K c) g (fun _ c => P8 c) 7 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oB + 168) hbP3).mono'
      (fun _ ⟨hR, hK⟩ => by det_simp [p3, ldScr, hR.1.2.2.1, hK.2.2.2]; exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), hf_q1, fits_64 hw (by decide)⟩)
      (fun c _ ⟨hR, hK⟩ _ => by
        have hmq1 : c.data.mem (q + 1) = mk.seed.length := (hR.1.2.2.2.2.2.2.2.2.1 (q + 1) (by omega)).trans hq1_eq
        exact ⟨recOutSt_regOnly hR (by rfl), hK, by det_simp [p3, ldScr, hR.1.2.2.1, hK.2.2.2, hmq1], by det_simp [p3, ldScr]⟩) le_rfl⟩
  have d8 : ∃ g, DetB (spec := spec) w M p (oB + 175) 122 P8 g
      (fun _ c => RecOutSt w fp hp m1 q0 isB xs3 c ∧ K c)
      (38 * ((recCapBytes - xs2.length) - (recCapBytes - xs3.length)) + 580) := by
    rcases hs_eq : mk.seed with _ | ⟨b0, bs_rest⟩
    · exact recIteT (PreT := P8)
        (ot := oB + 297) (lt := 0) (tT := 0) hbSeedI (fun _ _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hs_eq])
        (fun hbT => recNil hbT fun _ ⟨hR, hK, _⟩ => ⟨by simpa [xs3, hs_eq, bytesFld] using hR, hK⟩)
        (fun _ _ ⟨hR, hK, hxA, hu1⟩ => ⟨recOutSt_goto _ hR, hK, hxA, hu1⟩) (by simp) rfl (by simp) (by omega)
    · have hseed_ne : mk.seed.length ≠ 0 := by simp [hs_eq]
      have hbf_eq : bytesFld 0x2a#8 mk.seed = (0x2a#8 :: leb (mk.seed.length % 2 ^ 64)) ++ mk.seed := by simp [bytesFld, hs_eq, lenFld]
      let xs2h := xs2 ++ (0x2a#8 :: leb (mk.seed.length % 2 ^ 64))
      have hxs3_eq : xs2h ++ mk.seed = xs3 := by simp [xs2h, xs3, hbf_eq, List.append_assoc]
      have hrem_le : recCapBytes - xs2h.length ≤ recCapBytes - xs2.length := by simp only [xs2h, List.length_append]; omega
      have hfa_seed : Fits w (a + ((S + 1) + 9 * mk.seed.length) / w + 1) := by
        have hlt := hsl_seed.2.1 ((S + 1) + 9 * mk.seed.length) (by rw [List.length_append, fl_length, List.length_singleton]; omega)
        exact fits_mono hfh (by generalize (S + 1 + 9 * mk.seed.length) / w = qw at hlt ⊢; omega)
      exact recIteF (PreE := P8)
        hbSeedI (fun _ _ ⟨_, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hseed_ne])
        (fun hbE => by
          obtain ⟨hbSH, hbSM⟩ := blkSplit (oB := oB + 238)
            (by unfold mkSeedArm at hbE; simpa only [List.append_assoc] using hbE :
              BlockAt p (oB + 176) (emitCLenHdr 0x2a#8 (oB + 176) ++
                ((ldScr 6 u1 ++ [.const u5 1, .bin .add u1 u1 u5, .load xF u1] ++ ldScr 1 xA ++ ldScr 2 xS) ++
                  emitCFramedBytes (oB + 250)))) (by simp)
          obtain ⟨hbSPrep, hbSF⟩ := blkSplit (oB := oB + 250) hbSM (by simp)
          let E2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs2h c ∧ K c ∧
            c.data.regs xA = a ∧ c.data.regs xS = S + 1 ∧ c.data.regs xF = mk.seed.length
          have e1 := recLiftQ (emitCLenHdr_det (spec := spec) (M := M) 0x2a#8 (oB + 176) hbSH fp hp mk.seed.length m1 q0 isB xs2 hw hfh)
            (Pre' := P8) (Post := fun c => RecOutSt w fp hp m1 q0 isB xs2h c ∧ K c)
            (fun _ ⟨hR, _, hxA, _⟩ => ⟨hR, hxA⟩) (fun _ _ ⟨_, hK, _⟩ ⟨hR', hscr', _⟩ => ⟨hR', hKS hK hscr'⟩)
          have e2 : ∃ g, DetB (spec := spec) w M p (oB + 238) 12 (fun c => RecOutSt w fp hp m1 q0 isB xs2h c ∧ K c) g (fun _ c => E2 c) 12 :=
            ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oB + 238) hbSPrep).mono'
              (fun _ ⟨hR, hK⟩ => by
                det_simp [ldScr, hR.1.2.2.1, hK.2.2.2]
                exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), hf_q1,
                  fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
              (fun c _ ⟨hR, hK⟩ _ => by
                have hmq1 : c.data.mem (q + 1) = mk.seed.length := (hR.1.2.2.2.2.2.2.2.2.1 (q + 1) (by omega)).trans hq1_eq
                exact ⟨recOutSt_regOnly hR (by rfl), hK, by det_simp [ldScr, hR.1.2.2.1, hK.2.1],
                  by det_simp [ldScr, hR.1.2.2.1, hK.2.2.1], by det_simp [ldScr, hR.1.2.2.1, hK.2.2.2, hmq1]⟩) le_rfl⟩
          have e3 := recLiftQ (emitCFramedBytes_det (spec := spec) (M := M) (oB + 250) hbSF fp hp a (S + 1) mk.seed m1 q0 isB xs2h hw
              (fun i hi => hsl_seed.left.2.1 i (by rw [fl_length]; exact hi))
              (fun i hi => hsl_seed.left.2.2 i (by rw [fl_length]; exact hi)) (by simpa [fl_length] using hsl_seed.left.1) hfa_seed hfh)
            (Pre' := E2) (Post := fun c => RecOutSt w fp hp m1 q0 isB xs3 c ∧ K c)
            (fun _ ⟨hR, _, hxA, hxS, hxF⟩ => ⟨hR, hxA, hxS, hxF⟩) (fun _ _ ⟨_, hK, _⟩ ⟨hR', hscr', _⟩ => ⟨hxs3_eq ▸ hR', hKS hK hscr'⟩)
          exact detSeqEx (detSeqEx e1 e2 rfl rfl le_rfl) e3 rfl rfl le_rfl)
        (fun _ _ ⟨hR, hK, hxA, hu1⟩ => ⟨recOutSt_goto _ hR, hK, hxA, hu1⟩)
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (by simp) (by simp) (by rw [← hxs3_eq]; omega)
  have d9 : ∃ g, DetB (spec := spec) w M p (oB + 297) 26 (fun c => RecOutSt w fp hp m1 q0 isB xs3 c ∧ K c) g (fun _ c => A9 c) 26 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oB + 297) hbP4).mono'
      (fun c ⟨hR, hK⟩ => by
        have hmq1 : c.data.mem (q + 1) = mk.seed.length := (hR.1.2.2.2.2.2.2.2.2.1 (q + 1) (by omega)).trans hq1_eq
        det_simp [p4, ldScr, stScr, constByte, BitVec.toNat_ofNat, hR.1.2.2.1, hK.2.2.1, hK.2.2.2, hmq1,
          show (33 % 2 ^ 8 / 16) <<< 4 + 33 % 2 ^ 8 % 16 = 33 from rfl]
        exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), fits_mono hfh (by omega),
          fits_64 hw (by decide), hf_q1, fits_64 hw (by decide), hf_q2, fits_64 hw (by decide), fits_mono hfh (by omega),
          fits_64 hw (by decide), fits_mono hf_S_end (by omega), fits_64 hw (by decide), fits_64 hw (by decide),
          fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide), fits_mono hf_S_end (by omega),
          fits_mono hf_S_end (by omega), fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
      (fun c _ ⟨hR, hK⟩ _ => by
        have hmq1 : c.data.mem (q + 1) = mk.seed.length := (hR.1.2.2.2.2.2.2.2.2.1 (q + 1) (by omega)).trans hq1_eq
        have hm : (execs p4 c).data.mem = Function.update c.data.mem (hp + 6) (q + 2) := by det_simp [p4, ldScr, stScr, constByte, hR.1.2.2.1, hK.2.2.2]
        have hKC := keepNo26_upd (c := c) (c' := execs p4 c) (.inr rfl) hm
        exact ⟨recOutSt_preserve_upd hR (by decide) (by decide) (by simp [p4, ldScr, stScr, constByte]) hm (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> det_simp [p4, ldScr, stScr, constByte]),
          hK.1.trans hKC, (hKC 1 le_rfl (by decide) (by decide) (by decide)).trans hK.2.1, by rw [hm, Function.update_self],
          by det_simp [p4, ldScr, stScr, constByte, hR.1.2.2.1, hK.2.1, show hp + 1 ≠ hp + 6 by omega],
          by rw [hmk_enc_len]
             det_simp [p4, ldScr, stScr, constByte, BitVec.toNat_ofNat, hR.1.2.2.1, hK.2.2.1, hK.2.2.2, hmq1,
               show (33 % 2 ^ 8 / 16) <<< 4 + 33 % 2 ^ 8 % 16 = 33 from rfl]; omega⟩) le_rfl⟩
  have d10 := detLiftEx (rec_rdBit_det (spec := spec) (M := M) (oB + 323) a (S + 1 + (BitCodec.encode mk).length) hbEndBit fp hp m1 q0 isB bNext _ xs3 hw hfh hsl_next_bit)
    (Pre' := A9)
    (Post := fun c => RecOutSt w fp hp m1 q0 isB (xs ++ lenFld 0x22#8 (mkWireBody mk)) c ∧ KeepNo26 hp c0 c ∧
      c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 6) = q + 2 ∧ c.data.regs xA = a ∧
      c.data.regs xS = S + 1 + (BitCodec.encode mk).length ∧ c.data.regs u3 = (if mks.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0)
    (fun _ ⟨hR, _, _, _, hxA, hxS⟩ => ⟨hR, hxA, hxS⟩)
    (fun _ _ ⟨_, hK, hs1, hs6, hxA, hxS⟩ ⟨hR', hm', hKr', hu3', hu4'⟩ =>
      ⟨houtMk_eq ▸ hR', hK.trans (keepNo26_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs6,
       (hKr' xA (by decide)).trans hxA, (hKr' xS (by decide)).trans hxS, hu3'.trans hbNext_val, hu4'⟩)
  exact detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx d1 d2 rfl rfl le_rfl)
    d3 rfl rfl le_rfl) d4 rfl rfl le_rfl) d5 rfl rfl le_rfl) d6 rfl rfl le_rfl) d7 rfl rfl le_rfl)
    d8 rfl rfl le_rfl) d9 rfl rfl le_rfl) d10 rfl rfl (by rw [← houtMk_eq]; omega)

/-- `mkEmitLoop` inductive spec (`334` instrs): emits all `mk` wire frames in `mks`, advancing
`s6` by `2 * mks.length` and `xS` to the trailing `[false]` bit of `BitCodec.encode mks`. -/
theorem mkEmitLoop_det (oM : Nat) (hb : BlockAt p oM (mkEmitLoop oM))
    (fp hp a : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (tail : List Bool)
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020)) :
    ∀ (mks : List MessageKeyGenerator) (q S : Nat) (xs : List (BitVec 8)),
      MkTableAt m1 q mks →
      q + 2 * mks.length ≤ hp →
      SliceAt w m1 a hp S (BitCodec.encode mks ++ tail) →
      let outMks := (mks.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten
      ∃ g, DetB (spec := spec) w M p oM 334
        (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
          c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 6) = q ∧
          c.data.regs xA = a ∧ c.data.regs xS = S ∧
          c.data.regs u3 = (if mks.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0)
        g
        (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ outMks) c' ∧
          KeepNo26 hp c c' ∧
          c'.data.mem (hp + 1) = a ∧ c'.data.mem (hp + 6) = q + 2 * mks.length ∧
          c'.data.regs xA = a ∧ c'.data.regs xS = S + ((BitCodec.encode mks).length - 1))
        (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outMks).length)) +
          1550 * mks.length + 1)
  | [], q, S, xs, _, _, _ => by
    obtain ⟨hbr, _, _⟩ := loop_parts 332 hb
    refine recParam0 fun c0 => detMonoEx
      (recLDone (fp := fp) (hp := hp) (m1 := m1) (q0 := q0) (isB := isB) (xs := xs) (R := fun c => KeepNo26 hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 6) = q ∧
        c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs u3 = 0 ∧ c.data.regs u4 = 0)
        hbr fun _ _ ⟨_, _, _, _, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4])
      (fun _ ⟨⟨hR, hs1, hs6, hxA, hxS, hu3, hu4⟩, hc0⟩ => by subst hc0; exact ⟨hR, KeepNo26.refl hp _, hs1, hs6, hxA, hxS, hu3, hu4⟩)
      (fun _ _ _ ⟨hR, hK, hs1, hs6, hxA, hxS, _⟩ => ⟨by simpa using hR, hK, hs1, by simpa using hs6, hxA, by simpa [encode_list_nil] using hxS⟩) (by simp [List.append_nil])
  | mk :: mks, q, S, xs, ⟨hq0_eq, hq1_eq, hmk_rest⟩, hq_le, hsl => by
    obtain ⟨hbr, hbB, hj⟩ := loop_parts 332 hb
    simp only [List.length_cons] at hq_le
    let out1 := lenFld 0x22#8 (mkWireBody mk)
    let outRest := (mks.map fun m => lenFld 0x22#8 (mkWireBody m)).flatten
    have hsl_rest : SliceAt w m1 a hp (S + 1 + (BitCodec.encode mk).length) (BitCodec.encode mks ++ tail) := by
      rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl
      exact (by simpa [List.length_singleton] using hsl.right : SliceAt w m1 a hp (S + 1) (BitCodec.encode mk ++ (BitCodec.encode mks ++ tail))).right
    have hrem_mid : recCapBytes - ((xs ++ out1) ++ outRest).length ≤ recCapBytes - (xs ++ out1).length ∧
        recCapBytes - (xs ++ out1).length ≤ recCapBytes - xs.length := by simp only [List.length_append]; omega
    have henc_pos : 1 ≤ (BitCodec.encode mks).length := by cases mks <;> simp [encode_list_nil, encode_list_cons]
    refine recParam0 fun c0 => ?_
    let R0 (c : RAMCfg numRegs) : Prop := KeepNo26 hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 6) = q ∧
      c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs u3 = 1 ∧ c.data.regs u4 = 0
    let R1 (c : RAMCfg numRegs) : Prop := KeepNo26 hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 6) = q + 2 ∧
      c.data.regs xA = a ∧ c.data.regs xS = S + 1 + (BitCodec.encode mk).length ∧ c.data.regs u3 = (if mks.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0
    have dB := recLiftQ (mkEmitBody_det (spec := spec) (M := M) (oM + 1) hbB fp hp a q S mk mks tail m1 q0 isB xs hw hfh (by omega) hq0_eq hq1_eq hsl)
      (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ R0 c) (Post := fun c => RecOutSt w fp hp m1 q0 isB (xs ++ out1) c ∧ R1 c)
      (fun _ ⟨hR, _, hs1, hs6, hxA, hxS, _⟩ => ⟨hR, hs1, hs6, hxA, hxS⟩)
      (fun _ _ ⟨_, hK, _⟩ ⟨hR', hK', hs1', hs6', hxA', hxS', hu3', hu4'⟩ => ⟨hR', hK.trans hK', hs1', hs6', hxA', hxS', hu3', hu4'⟩)
    have dR := recLiftQ (mkEmitLoop_det oM hb fp hp a m1 q0 isB tail hw hfh mks (q + 2) (S + 1 + (BitCodec.encode mk).length) (xs ++ out1) hmk_rest (by omega) hsl_rest)
      (Pre' := fun c => RecOutSt w fp hp m1 q0 isB (xs ++ out1) c ∧ R1 c)
      (Post := fun c => RecOutSt w fp hp m1 q0 isB ((xs ++ out1) ++ outRest) c ∧ KeepNo26 hp c0 c ∧
        c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 6) = (q + 2) + 2 * mks.length ∧ c.data.regs xA = a ∧
        c.data.regs xS = (S + 1 + (BitCodec.encode mk).length) + ((BitCodec.encode mks).length - 1))
      (fun _ ⟨hR, _, hs1, hs6, hxA, hxS, hu3, hu4⟩ => ⟨hR, hs1, hs6, hxA, hxS, hu3, hu4⟩)
      (fun _ _ ⟨_, hK, _⟩ ⟨hR', hK', hs1', hs6', hxA', hxS'⟩ => ⟨hR', hK.trans hK', hs1', hs6', hxA', hxS'⟩)
    exact detMonoEx (recLStep (R1 := R0) hbr hj (fun _ _ ⟨_, _, _, _, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4]) dB dR)
      (fun _ ⟨⟨hR, hs1, hs6, hxA, hxS, hu3, hu4⟩, hc0⟩ => by subst hc0; exact ⟨hR, KeepNo26.refl hp _, hs1, hs6, hxA, hxS, hu3, hu4⟩)
      (fun _ _ _ ⟨hR, hK, hs1, hs6, hxA, hxS⟩ =>
        ⟨by simpa only [out1, outRest, List.map_cons, List.flatten_cons, List.append_assoc] using hR, hK, hs1,
         by rw [List.length_cons]; omega, hxA, by rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton]; omega⟩)
      (by have hfl_eq : (xs ++ out1) ++ outRest = xs ++ ((mk :: mks).map fun m => lenFld 0x22#8 (mkWireBody m)).flatten := by simp [out1, outRest, List.append_assoc]
          rw [← hfl_eq, List.length_cons]; dsimp only [out1, outRest] at hrem_mid ⊢; omega)

/-- Shared tail `stScr 2 u1 ++ [.const u4 2]` (`4` instrs, `4` steps) for `skCkSetup_{recv,sender}_det`. -/
private theorem skCkSetupTail_det (o : Nat) (hb : BlockAt p o (stScr 2 u1 ++ [.const u4 2]))
    (fp hp a S1 s2Val s3Val : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool)
    (xs : List (BitVec 8)) (c0 : RAMCfg numRegs) (hw : 64 ≤ w) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 4
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
        c.data.regs xA = a ∧ c.data.regs xS = S1 ∧ c.data.regs u1 = s2Val ∧ c0.data.mem (hp + 3) = s3Val)
      g
      (fun _ c' => RecOutSt w fp hp m1 q0 isB xs c' ∧ KeepNo2 hp c0 c' ∧
        c'.data.mem (hp + 2) = s2Val ∧ c'.data.mem (hp + 3) = s3Val ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S1 ∧ c'.data.regs u1 = s2Val ∧ c'.data.regs u4 = 2) 4 :=
  ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb).mono'
    (fun _ ⟨hR, _, _, _, _, _⟩ => by
      det_simp [stScr, hR.1.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide)⟩)
    (fun c _ ⟨hR, hm0, hxA, hxS, hu1, hs3⟩ _ => by
      have hm : (execs (stScr 2 u1 ++ [.const u4 2]) c).data.mem = Function.update c0.data.mem (hp + 2) s2Val := by
        det_simp [stScr, hR.1.2.2.1, hm0, hu1]
      exact ⟨recOutSt_of_scr_keep hR (by rfl) (fun z hz => by rw [hm, hm0, Function.update_of_ne (by omega)]),
        keepNo2_upd2 hm, by rw [hm, Function.update_self], by rw [hm, Function.update_of_ne (by omega)]; exact hs3,
        by det_simp [stScr, hxA], by det_simp [stScr, hxS], by det_simp [stScr, hu1], by det_simp [stScr]⟩) le_rfl⟩

/-- `skCkSetup` spec for `s3 = 0` (`ReceiverChain`, `24` instrs, `25` steps). -/
private theorem skCkSetup_recv_det (oP : Nat) (hb : BlockAt p oP (skCkSetup oP))
    (fp hp a S : Nat) (ckOpt : Option ChainKey) (rest : List Bool)
    (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hsl : SliceAt w m1 a hp S (BitCodec.encode ckOpt ++ rest)) :
    let s2Val := if ckOpt.isSome then 1 else 2
    ∃ g, DetB (spec := spec) w M p oP 24
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 3) = 0 ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs c' ∧ KeepNo2 hp c c' ∧
        c'.data.mem (hp + 2) = s2Val ∧ c'.data.mem (hp + 3) = 0 ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S + 1 ∧
        c'.data.regs u1 = s2Val ∧ c'.data.regs u4 = 2)
      25 := by
  let armE := rdBitCode ++ [.const u5 1, .bin .add xS xS u5, .const u1 2, .bin .sub u1 u1 u3]
  have hfh15 : Fits w (hp + 15) := fits_mono hfh (by omega)
  obtain ⟨hbIte, hbEnd⟩ := blkSplit (oB := oP + 20)
    (by unfold skCkSetup at hb; simpa only [armE, List.append_assoc] using hb :
      BlockAt p oP (((ldScr 3 u2 ++ [.const u4 1]) ++ iteCode (.eq u2 u4) armE [.const u1 0] (oP + 4)) ++
        (stScr 2 u1 ++ [.const u4 2]))) (by simp [armE])
  let bTag := ckOpt.isSome; let s2Val := if ckOpt.isSome then 1 else 2
  have hsl_bit : SliceAt w m1 a hp S ([bTag] ++ ((match ckOpt with | none => [] | some ck => BitCodec.encode ck) ++ rest)) := by
    dsimp only [bTag]; cases ckOpt with | none => simpa [encode_opt_none] using hsl | some ck => simpa [encode_opt_some, List.append_assoc] using hsl
  have hfS1 : Fits w (S + 1) := fits_mono hsl_bit.1 (by simp)
  refine recParam0 fun c0 => ?_
  let P0 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
    c.data.regs xA = a ∧ c.data.regs xS = S ∧ c0.data.mem (hp + 3) = 0
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
    c.data.regs xA = a ∧ c.data.regs xS = S + 1 ∧ c.data.regs u1 = s2Val ∧ c0.data.mem (hp + 3) = 0
  have dIte : ∃ g, DetB (spec := spec) w M p oP 20 P0 g (fun _ c => M1 c) 19 :=
    recScrIteF (val := 0) (tE := 13) hbIte hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide)
      (by decide) hfh15 (by decide) (fun _ ⟨hR, hm, _, _, hs3⟩ => ⟨hR, by rw [hm]; exact hs3⟩)
      (fun _ _ ⟨_, hm, hxA, hxS, hs3⟩ hR' hm' hreg =>
        ⟨hR', hm'.trans hm, (hreg xA (by decide) (by decide) (by decide)).trans hxA,
         (hreg xS (by decide) (by decide) (by decide)).trans hxS, hs3⟩)
      (fun hbE => by
        obtain ⟨hbRB, hbSub⟩ := blkSplit (oB := oP + 14) (by simpa only [armE] using hbE) (by simp)
        have d1 := detLiftEx (rec_rdBit_det (spec := spec) (M := M) (oP + 5) a S hbRB fp hp m1 q0 isB bTag _ xs hw hfh hsl_bit)
          (Pre' := P0) (Post := fun c => P0 c ∧ c.data.regs u3 = bTag.toNat)
          (fun _ ⟨hR, _, hxA, hxS, _⟩ => ⟨hR, hxA, hxS⟩)
          (fun _ _ ⟨_, hm0, hxA, hxS, hs3⟩ ⟨hR', hm', hK', hu3', _⟩ =>
            ⟨⟨hR', hm'.trans hm0, (hK' xA (by decide)).trans hxA, (hK' xS (by decide)).trans hxS, hs3⟩, hu3'⟩)
        have d2 : ∃ g, DetB (spec := spec) w M p (oP + 14) 4 (fun c => P0 c ∧ c.data.regs u3 = bTag.toNat) g (fun _ c => M1 c) 4 :=
          ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oP + 14) hbSub).mono'
            (fun _ ⟨⟨_, _, _, hxS, _⟩, hu3⟩ => by
              have hb_le : bTag.toNat ≤ 1 := by cases bTag <;> decide
              det_simp [hxS, hu3]; exact ⟨fits_64 hw (by decide), hfS1, fits_64 hw (by decide), fits_64 hw (by omega)⟩)
            (fun _ _ ⟨⟨hR, hm, hxA, hxS, hs3⟩, hu3⟩ _ =>
              ⟨recOutSt_regOnly hR (by rfl), hm, by det_simp [hxA], by det_simp [hxS],
               by dsimp only [bTag] at hu3; cases ckOpt <;> (det_simp [s2Val, hu3]; try rfl), hs3⟩) le_rfl⟩
        exact detSeqEx d1 d2 rfl rfl (by omega))
      (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
      (by simp [armE]) (by simp [armE]) (by omega)
  exact detMonoEx (detSeqEx dIte (skCkSetupTail_det (oP + 20) hbEnd fp hp a (S + 1) s2Val 0 m1 q0 isB xs c0 hw hfh) rfl rfl (by omega))
    (fun _ ⟨⟨hR, hs3, hxA, hxS⟩, hc0⟩ => by subst hc0; exact ⟨hR, rfl, hxA, hxS, hs3⟩) (fun _ _ _ h => h) le_rfl

/-- `skCkSetup` spec for `s3 = 1` (`SenderChain`, `24` instrs, `15` steps). -/
private theorem skCkSetup_sender_det (oP : Nat) (hb : BlockAt p oP (skCkSetup oP))
    (fp hp a S : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p oP 24
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 3) = 1 ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs c' ∧ KeepNo2 hp c c' ∧
        c'.data.mem (hp + 2) = 0 ∧ c'.data.mem (hp + 3) = 1 ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S ∧
        c'.data.regs u1 = 0 ∧ c'.data.regs u4 = 2)
      15 := by
  let armE := rdBitCode ++ [.const u5 1, .bin .add xS xS u5, .const u1 2, .bin .sub u1 u1 u3]
  have hfh15 : Fits w (hp + 15) := fits_mono hfh (by omega)
  obtain ⟨hbIte, hbEnd⟩ := blkSplit (oB := oP + 20)
    (by unfold skCkSetup at hb; simpa only [armE, List.append_assoc] using hb :
      BlockAt p oP (((ldScr 3 u2 ++ [.const u4 1]) ++ iteCode (.eq u2 u4) armE [.const u1 0] (oP + 4)) ++
        (stScr 2 u1 ++ [.const u4 2]))) (by simp [armE])
  refine recParam0 fun c0 => ?_
  let P0 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
    c.data.regs xA = a ∧ c.data.regs xS = S ∧ c0.data.mem (hp + 3) = 1
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
    c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs u1 = 0 ∧ c0.data.mem (hp + 3) = 1
  have dIte : ∃ g, DetB (spec := spec) w M p oP 20 P0 g (fun _ c => M1 c) 7 :=
    recScrIteT (tT := 1) hbIte hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide)
      (by decide) hfh15 (fun _ ⟨hR, hm, _, _, hs3⟩ => ⟨hR, by rw [hm]; exact hs3⟩)
      (fun _ _ ⟨_, hm, hxA, hxS, hs3⟩ hR' hm' hreg =>
        ⟨hR', hm'.trans hm, (hreg xA (by decide) (by decide) (by decide)).trans hxA,
         (hreg xS (by decide) (by decide) (by decide)).trans hxS, hs3⟩)
      (fun hbT => detLiftEx (recConst_det (spec := spec) (M := M) (oP + 19) u1 0 hbT fp hp m1 q0 isB xs (fits_64 hw (by decide)) (by decide))
        (Pre' := P0) (Post := M1) (fun _ h => h.1)
        (fun _ _ ⟨_, hm, hxA, hxS, hs3⟩ ⟨hR', hm', hu1', hreg⟩ =>
          ⟨hR', hm'.trans hm, (hreg xA (by decide)).trans hxA, (hreg xS (by decide)).trans hxS, hu1', hs3⟩))
      (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (by simp [armE]) rfl (by simp [armE]) (by omega)
  exact detMonoEx (detSeqEx dIte (skCkSetupTail_det (oP + 20) hbEnd fp hp a S 0 1 m1 q0 isB xs c0 hw hfh) rfl rfl (by omega))
    (fun _ ⟨⟨hR, hs3, hxA, hxS⟩, hc0⟩ => by subst hc0; exact ⟨hR, rfl, hxA, hxS, hs3⟩) (fun _ _ _ h => h) le_rfl

/-- Wire bytes for optional `ChainKey` inside `ReceiverChain`. -/
@[expose] def rcCkWire : Option ChainKey → List (BitVec 8)
  | none => []
  | some ck =>
    [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++
      u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key)

/-- Wire bytes for optional `SenderChain` (Field 6). -/
@[expose] def scWireOut : Option SenderChain → List (BitVec 8)
  | none => []
  | some sc =>
    [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat),
     0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList ++
    ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++
    ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++
      u32Fld 0x08#8 sc.chainKey.index.toNat ++
      ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key))

/-- I/O word budget for `ReceiverChain` list matching `ghostStIo`. -/
@[expose] def rcsIoSum : List ReceiverChain → Nat
  | [] => 0
  | rc :: rcs =>
    (8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum) + rcsIoSum rcs

private theorem rcsIoSum_eq :
    ∀ rcs : List ReceiverChain,
      rcsIoSum rcs =
        (rcs.map fun rc =>
          8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum
  | [] => rfl
  | rc :: rcs => by simp only [rcsIoSum, List.map_cons, List.sum_cons, rcsIoSum_eq rcs]

private theorem two_mul_mks_le_io :
    ∀ mks : List MessageKeyGenerator,
      2 * mks.length ≤ (mks.map fun mk => (mk.seed.length + 31) / 32 + 2).sum
  | [] => by simp
  | mk :: mks => by simp only [List.length_cons, List.map_cons, List.sum_cons]; have := two_mul_mks_le_io mks; omega

private theorem bool_not_isEmpty_toNat {α : Type} (xs : List α) :
    (!xs.isEmpty).toNat = if xs.isEmpty then 0 else 1 := by cases xs <;> rfl

private theorem slice_list_tag {α : Type} [BitCodec α] {a hp S : Nat} {m : Nat → Nat}
    {xs : List α} {tail : List Bool}
    (hsl : SliceAt w m a hp S (BitCodec.encode xs ++ tail)) :
    ∃ rest, SliceAt w m a hp S ([!xs.isEmpty] ++ rest) := by
  cases xs with
  | nil => exact ⟨tail, by simpa [encode_list_nil] using hsl⟩
  | cons x xs' => exact ⟨BitCodec.encode x ++ (BitCodec.encode xs' ++ tail), by simpa [encode_list_cons, List.append_assoc] using hsl⟩

/-- `chainHdrSender` spec (`105` instrs, `220` steps): peeks `sc.chainKey.index` at `S0 + 768`
and emits `[0x32, 105 + u32FldLen sc.chainKey.index]`, preserving `xS = S0` and `KeepScr1 hp`. -/
private theorem chainHdrSender_det (oS : Nat) (hb : BlockAt p oS (chainHdrSender oS))
    (fp hp a S0 : Nat) (sc : SenderChain) (rest : List Bool)
    (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hsl : SliceAt w m1 a hp S0 (BitCodec.encode sc ++ rest))
    (hfh : Fits w (hp + 108020)) :
    let hdrSc := [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat)]
    ∃ g, DetB (spec := spec) w M p oS 105
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.regs xA = a ∧ c.data.regs xS = S0)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ hdrSc) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xS = S0)
      220 := by
  have hsl_idx : SliceAt w m1 a hp (S0 + 768) (BitCodec.encode sc.chainKey.index ++ rest) := by
    rw [encode_senderChain_eq, List.append_assoc, List.append_assoc, List.append_assoc] at hsl
    simpa [encode_pk_len, encode_privKey_len, encode_bv_length, Nat.add_assoc] using hsl.right.right.right
  have hf768 : Fits w (S0 + 768) := fits_mono hsl_idx.1 (by omega)
  have hsc_u32 := u32FldLen_le_6 sc.chainKey.index.isLt
  let pk0 := [.copy xE xS] ++ const256 u5 ++ [.const u2 3, .bin .mul u5 u5 u2, .bin .add xS xS u5]
  obtain ⟨hbPk0, hbs1⟩ := blkSplit (oB := oS + 8)
    (by unfold chainHdrSender peekScIdxCode at hb; simpa only [pk0, List.append_assoc] using hb :
      BlockAt p oS (pk0 ++ (rdKCode 4 8 ++ ([.copy xS xE, .copy xA u3] ++
        (u32FldLenCode (oS + 37) ++ emitCTagDynLen 0x32#8 105 (oS + 53)))))) (by simp [pk0])
  obtain ⟨hbPkR, hbs2⟩ := blkSplit (oB := oS + 35) hbs1 (by simp)
  obtain ⟨hbPk2, hbs3⟩ := blkSplit (oB := oS + 37) hbs2 (by simp)
  obtain ⟨hbU, hbDyn⟩ := blkSplit (oB := oS + 53) hbs3 (by simp)
  refine recParam0 fun c0 => ?_
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
    c.data.regs xA = a ∧ c.data.regs xS = S0 + 768 ∧ c.data.regs xE = S0
  let M2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
    c.data.regs xE = S0 ∧ c.data.regs u3 = sc.chainKey.index.toNat
  let M3 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
    c.data.regs xA = sc.chainKey.index.toNat ∧ c.data.regs xS = S0
  let M4 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
    c.data.regs u3 = u32FldLen sc.chainKey.index.toNat ∧ c.data.regs xS = S0
  have d0 : ∃ g, DetB (spec := spec) w M p oS 8
      (fun c => (RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0) ∧ c = c0) g (fun _ c => M1 c) 8 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ oS hbPk0).mono'
      (fun _ ⟨⟨_, _, hxS⟩, _⟩ => by
        det_simp [pk0, const256, hxS]
        exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide),
          fits_64 hw (by decide), fits_64 hw (by decide), hf768⟩)
      (fun _ _ ⟨⟨hR, hxA, hxS⟩, hc0⟩ _ => by
        subst hc0; exact ⟨recOutSt_regOnly hR (by rfl), rfl, by det_simp [pk0, const256, hxA],
          by det_simp [pk0, const256, hxS], by det_simp [pk0, const256, hxS]⟩) le_rfl⟩
  have d1 := detLiftEx (rec_rd32_det (spec := spec) (M := M) (oS + 8) a (S0 + 768) hbPkR fp hp m1 q0 isB
      sc.chainKey.index rest xs hw hfh hsl_idx) (Pre' := M1) (Post := M2)
    (fun _ ⟨hR, _, hxA, hxS, _⟩ => ⟨hR, hxA, hxS⟩)
    (fun _ _ ⟨_, hm, _, _, hxE⟩ ⟨hR', hm', hK', hu3'⟩ => ⟨hR', hm'.trans hm, (hK' xE (by decide)).trans hxE, hu3'⟩)
  have d2 : ∃ g, DetB (spec := spec) w M p (oS + 35) 2 M2 g (fun _ c => M3 c) 2 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oS + 35) hbPk2).mono' (fun _ _ => ⟨trivial, trivial, trivial⟩)
      (fun _ _ ⟨hR, hm, hxE, hu3⟩ _ => ⟨recOutSt_regOnly hR (by rfl), hm, by det_simp [hu3], by det_simp [hxE]⟩) le_rfl⟩
  have d3 := recLiftQ (rec_u32FldLen_det (spec := spec) (M := M) (oS + 37) hbU fp hp sc.chainKey.index.toNat m1 q0 isB xs hw sc.chainKey.index.isLt)
    (Pre' := M3) (Post := M4) (fun _ ⟨hR, _, hxA, _⟩ => ⟨hR, hxA⟩)
    (fun _ _ ⟨_, hm, _, hxS⟩ ⟨hR', hm', hu3', hrs'⟩ => ⟨hR', hm'.trans hm, hu3', (hrs' xS (by decide) (by decide)).trans hxS⟩)
  have d4 := recLiftQ (emitCTagDynLen_det (spec := spec) (M := M) 0x32#8 105 (oS + 53) hbDyn fp hp
      (u32FldLen sc.chainKey.index.toNat) m1 q0 isB xs hw (by omega) hfh) (Pre' := M4)
    (Post := fun c' => RecOutSt w fp hp m1 q0 isB (xs ++ [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat)]) c' ∧
      KeepScr1 hp c0 c' ∧ c'.data.regs xS = S0)
    (fun _ ⟨hR, _, hu3, _⟩ => ⟨hR, hu3⟩)
    (fun _ _ ⟨_, hm, _, hxS⟩ ⟨hR', hscr', hxS'⟩ => ⟨hR', keepScr1_trans (keepScr1_of_mem_eq hm) hscr', hxS'.trans hxS⟩)
  exact detSeqEx (detSeqEx (detSeqEx (detSeqEx d0 d1 rfl rfl le_rfl) d2 rfl rfl le_rfl) d3 rfl rfl le_rfl) d4 rfl rfl (by omega)

/-- `chainHdrRecv` spec (`73` instrs, `560` steps): advances `xS` to `S + 1`, loads
`(rcWireBody rc).length` from `m1 q`, sets `s6 := q + 3`, and emits
`0x3a :: leb ((rcWireBody rc).length % 2^64)`. -/
private theorem chainHdrRecv_det (oR : Nat) (hb : BlockAt p oR (chainHdrRecv oR))
    (fp hp q S L : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020)) (hfS1 : Fits w (S + 1))
    (hq_le : q + 3 ≤ hp) (hq0_eq : m1 q = L) :
    ∃ g, DetB (spec := spec) w M p oR 73
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 6) = q ∧ c.data.regs xS = S)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ (0x3a#8 :: leb (L % 2 ^ 64))) c' ∧
        KeepNo26 hp c c' ∧ c'.data.mem (hp + 6) = q + 3 ∧ c'.data.regs xS = S + 1)
      560 := by
  let hdrPre := [.const u5 1, .bin .add xS xS u5] ++
    (ldScr 6 u1 ++ ([.load xA u1, .const u4 3, .bin .add u1 u1 u4] ++ stScr 6 u1))
  obtain ⟨hb0, hbE⟩ := blkSplit (oB := oR + 11)
    (by unfold chainHdrRecv at hb; simpa only [hdrPre, List.append_assoc] using hb :
      BlockAt p oR (hdrPre ++ emitCLenHdr 0x3a#8 (oR + 11))) (by simp [hdrPre])
  refine recParam0 fun c0 => ?_
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepNo26 hp c0 c ∧
    c.data.mem (hp + 6) = q + 3 ∧ c.data.regs xA = L ∧ c.data.regs xS = S + 1
  have d0 : ∃ g, DetB (spec := spec) w M p oR 11
      (fun c => (RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem (hp + 6) = q ∧ c.data.regs xS = S) ∧ c = c0) g (fun _ c => M1 c) 11 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ oR hb0).mono'
      (fun _ ⟨⟨hR, hs6, hxS⟩, _⟩ => by
        det_simp [hdrPre, ldScr, stScr, hR.1.2.2.1, hs6, hxS]
        exact ⟨fits_64 hw (by decide), hfS1, fits_64 hw (by decide), fits_mono hfh (by omega),
          fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
      (fun c _ ⟨⟨hR, hs6, hxS⟩, hc0⟩ _ => by
        subst hc0
        have hmq : c.data.mem q = L := (hR.1.2.2.2.2.2.2.2.2.1 q (by omega)).trans hq0_eq
        have hm : (execs hdrPre c).data.mem = Function.update c.data.mem (hp + 6) (q + 3) := by
          det_simp [hdrPre, ldScr, stScr, hR.1.2.2.1, hs6]
        exact ⟨recOutSt_of_scr_keep hR (by rfl) (fun z hz => by rw [hm, Function.update_of_ne (by omega)]),
          keepNo26_upd (.inr rfl) hm, by rw [hm, Function.update_self],
          by det_simp [hdrPre, ldScr, stScr, hR.1.2.2.1, hs6, hmq], by det_simp [hdrPre, ldScr, stScr, hxS]⟩) le_rfl⟩
  have d1 := recLiftQ (emitCLenHdr_det (spec := spec) (M := M) 0x3a#8 (oR + 11) hbE fp hp L m1 q0 isB xs hw hfh)
    (Pre' := M1) (Post := fun c' => RecOutSt w fp hp m1 q0 isB (xs ++ (0x3a#8 :: leb (L % 2 ^ 64))) c' ∧
      KeepNo26 hp c0 c' ∧ c'.data.mem (hp + 6) = q + 3 ∧ c'.data.regs xS = S + 1)
    (fun _ ⟨hR, _, _, hxA, _⟩ => ⟨hR, hxA⟩)
    (fun _ _ ⟨_, hK, hs6, _, hxS⟩ ⟨hR', hscr', hxS'⟩ =>
      ⟨hR', hK.trans (KeepNo26.of_keepScr1 hscr'), (hscr' 6 (by decide) (by decide)).trans hs6, hxS'.trans hxS⟩)
  exact detSeqEx d0 d1 rfl rfl (by omega)

/-- Combined `skCkSetup` + `skCkLoop` for `ReceiverChain` (`s3 = 0`, `336` instrs, `2700` steps). -/
private theorem skCkRecv_det (oP : Nat)
    (hb : BlockAt p oP (skCkSetup oP ++ skCkLoop (oP + 24)))
    (fp hp a S : Nat) (ckOpt : Option ChainKey) (rest : List Bool)
    (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hsl : SliceAt w m1 a hp S (BitCodec.encode ckOpt ++ rest)) :
    ∃ g, DetB (spec := spec) w M p oP 336
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧
        c.data.regs xA = a ∧ c.data.regs xS = S)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ rcCkWire ckOpt) c' ∧
        KeepNo2 hp c c' ∧ c'.data.mem (hp + 3) = 0 ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S + (BitCodec.encode ckOpt).length)
      2700 := by
  obtain ⟨hbSet, hbLoop⟩ := blkSplit (oB := oP + 24) hb (by simp)
  refine recParam0 fun c0 => ?_
  let s2Val := if ckOpt.isSome then 1 else 2
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepNo2 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = s2Val ∧ c.data.mem (hp + 3) = 0 ∧
    c.data.regs xA = a ∧ c.data.regs xS = S + 1 ∧ c.data.regs u1 = s2Val ∧ c.data.regs u4 = 2
  have dSet := recLiftQ (skCkSetup_recv_det (spec := spec) (M := M) oP hbSet fp hp a S ckOpt rest m1 q0 isB xs hw hfh hsl)
    (Pre' := fun c => (RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧
      c.data.regs xA = a ∧ c.data.regs xS = S) ∧ c = c0) (Post := M1)
    (fun _ ⟨⟨hR, _, hs3, hxA, hxS⟩, _⟩ => ⟨hR, hs3, hxA, hxS⟩)
    (fun _ _ ⟨⟨_, hs1, _, _, _⟩, hc0⟩ ⟨hR', hK', hs2', hs3', hxA', hxS', hu1', hu4'⟩ => by
      subst hc0; exact ⟨hR', hK', (hK' 1 le_rfl (by decide) (by decide)).trans hs1, hs2', hs3', hxA', hxS', hu1', hu4'⟩)
  cases ckOpt with
  | none =>
    have dLp := recLiftQ (skCkLoop_done (spec := spec) (M := M) (oP + 24) hbLoop fp hp a (S + 1) m1 q0 isB xs)
      (Pre' := M1) (Post := fun c' => RecOutSt w fp hp m1 q0 isB (xs ++ rcCkWire none) c' ∧ KeepNo2 hp c0 c' ∧
        c'.data.mem (hp + 3) = 0 ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S + (BitCodec.encode (none : Option ChainKey)).length)
      (fun _ ⟨hR, _, _, _, _, hxA, hxS, hu1, hu4⟩ => ⟨hR, hxA, hxS, by simpa [s2Val] using hu1, hu4⟩)
      (fun _ _ ⟨_, hK, _, _, hs3, _, _, _, _⟩ ⟨hR', hK', hxA', hxS'⟩ =>
        ⟨by simpa [rcCkWire] using hR', hK.trans hK', (hK' 3 (by decide) (by decide) (by decide)).trans hs3,
         hxA', by simpa [encode_opt_none] using hxS'⟩)
    exact detSeqEx dSet dLp rfl rfl (by omega)
  | some ck =>
    have hsl_ck : SliceAt w m1 a hp (S + 1) (BitCodec.encode ck ++ rest) := by
      rw [encode_opt_some, List.append_assoc] at hsl; simpa [List.length_singleton] using hsl.right
    have dLp := recLiftQ (skCkLoop_ck (spec := spec) (M := M) (oP + 24) hbLoop fp hp a (S + 1) ck rest m1 q0 isB xs hw hsl_ck hfh)
      (Pre' := M1) (Post := fun c' => RecOutSt w fp hp m1 q0 isB (xs ++ rcCkWire (some ck)) c' ∧ KeepNo2 hp c0 c' ∧
        c'.data.mem (hp + 3) = 0 ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S + (BitCodec.encode (some ck)).length)
      (fun _ ⟨hR, _, hs1, hs2, _, hxA, hxS, hu1, hu4⟩ => ⟨hR, hs1, by simpa [s2Val] using hs2, hxA, hxS, by simpa [s2Val] using hu1, hu4⟩)
      (fun _ _ ⟨_, hK, _, _, hs3, _, _, _, _⟩ ⟨hR', hK', hxA', hxS'⟩ =>
        ⟨by simpa only [rcCkWire, List.append_assoc] using hR', hK.trans hK',
         (hK' 3 (by decide) (by decide) (by decide)).trans hs3, hxA',
         by rw [encode_opt_some, encode_chainKey_eq, List.length_append, List.length_append, List.length_singleton, encode_bv_length, encode_bv_length]; omega⟩)
    exact detSeqEx dSet dLp rfl rfl (by omega)

/-- Shared `[.const u1 0] ++ stScr 3 u1 ++ rdBitCode` (`13` instrs, `13` steps) for `chainLoopBody_sender_det` & `segB23_det`. -/
private theorem zeroScr3RdBit_det (o a S : Nat)
    (hb : BlockAt p o (([RAMInstr.const u1 0] ++ stScr 3 u1) ++ rdBitCode))
    (fp hp q : Nat) (b : Bool) (rest : List Bool) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool)
    (xs : List (BitVec 8)) (c0 : RAMCfg numRegs) (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hsl : SliceAt w m1 a hp S ([b] ++ rest)) :
    ∃ g, DetB (spec := spec) w M p o 13
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ KeepCore hp c0 c ∧
        c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S) g
      (fun _ c' => RecOutSt w fp hp m1 q0 isB xs c' ∧ KeepCore hp c0 c' ∧
        c'.data.mem (hp + 1) = a ∧ c'.data.mem (hp + 3) = 0 ∧ c'.data.mem (hp + 6) = q ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S ∧ c'.data.regs u3 = b.toNat ∧ c'.data.regs u4 = 0) 13 := by
  obtain ⟨hbZ, hbRB⟩ := blkSplit (oB := o + 4) hb (by simp)
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepCore hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S
  have dZ := detLiftEx (recConstStScr_det (spec := spec) (M := M) o 3 u1 0 hbZ fp hp m1 q0 isB xs hw (by decide) (by decide)
      (fits_64 hw (by decide)) (by decide) (by decide) (fits_mono hfh (by omega)))
    (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ KeepCore hp c0 c ∧
      c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
    (Post := M1) (fun _ h => h.1)
    (fun _ _ ⟨_, hK, hs1, hs6, hxA, hxS⟩ ⟨hR', hm', _, hreg⟩ =>
      ⟨hR', hK.trans (keepCore_upd (.inr (.inl rfl)) hm'),
       by rw [hm', Function.update_of_ne (by omega)]; exact hs1,
       by rw [hm', Function.update_self],
       by rw [hm', Function.update_of_ne (by omega)]; exact hs6,
       (hreg xA (by decide) (by decide)).trans hxA, (hreg xS (by decide) (by decide)).trans hxS⟩)
  have dRB := detLiftEx (rec_rdBit_det (spec := spec) (M := M) (o + 4) a S hbRB fp hp m1 q0 isB b rest xs hw hfh hsl)
    (Pre' := M1) (Post := fun c' => RecOutSt w fp hp m1 q0 isB xs c' ∧ KeepCore hp c0 c' ∧
      c'.data.mem (hp + 1) = a ∧ c'.data.mem (hp + 3) = 0 ∧ c'.data.mem (hp + 6) = q ∧
      c'.data.regs xA = a ∧ c'.data.regs xS = S ∧ c'.data.regs u3 = b.toNat ∧ c'.data.regs u4 = 0)
    (fun _ ⟨hR, _, _, _, _, hxA, hxS⟩ => ⟨hR, hxA, hxS⟩)
    (fun _ _ ⟨_, hK, hs1, hs3, hs6, hxA, hxS⟩ ⟨hR', hm', hKr', hu3', hu4'⟩ =>
      ⟨hR', hK.trans (keepCore_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
       (congrFun hm' _).trans hs6, (hKr' xA (by decide)).trans hxA, (hKr' xS (by decide)).trans hxS, hu3', hu4'⟩)
  exact detSeqEx dZ dRB rfl rfl (by omega)

/-- `chainLoopBody` spec for `s3 = 0` (`ReceiverChain`, `1020` instrs). -/
private theorem chainLoopBody_recv_det (oC : Nat) (hb : BlockAt p oC (chainLoopBody oC))
    (fp hp a q S : Nat) (rc : ReceiverChain) (rcs : List ReceiverChain) (tail : List Bool)
    (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hq_le : q + 3 + 2 * rc.messageKeys.length ≤ hp)
    (hq0_eq : m1 q = (rcWireBody rc).length)
    (hmk_tbl : MkTableAt m1 (q + 3) rc.messageKeys)
    (hsl : SliceAt w m1 a hp S (BitCodec.encode (rc :: rcs) ++ tail)) :
    let outRc := lenFld 0x3a#8 (rcWireBody rc)
    let q_next := q + 3 + 2 * rc.messageKeys.length
    let S_next := S + 1 + (BitCodec.encode rc).length
    ∃ g, DetB (spec := spec) w M p oC 1020
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 6) = q ∧
        c.data.regs xA = a ∧ c.data.regs xS = S)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ outRc) c' ∧
        KeepNo26 hp c c' ∧
        c'.data.mem (hp + 1) = a ∧ c'.data.mem (hp + 3) = 0 ∧ c'.data.mem (hp + 6) = q_next ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S_next ∧
        c'.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c'.data.regs u4 = 0)
      (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outRc).length)) +
        1550 * rc.messageKeys.length + 5450) := by
  rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl
  have hsl_rc_rest : SliceAt w m1 a hp (S + 1) (BitCodec.encode rc ++ (BitCodec.encode rcs ++ tail)) := by
    simpa [List.length_singleton] using hsl.right
  have hsl_rcs : SliceAt w m1 a hp (S + 1 + (BitCodec.encode rc).length) (BitCodec.encode rcs ++ tail) := hsl_rc_rest.right
  have hsl_rc_parts : SliceAt w m1 a hp (S + 1)
      (BitCodec.encode rc.senderRatchetKey ++ (BitCodec.encode rc.chainKey ++ (BitCodec.encode rc.messageKeys ++ (BitCodec.encode rcs ++ tail)))) := by
    rw [encode_receiverChain_eq, List.append_assoc, List.append_assoc] at hsl_rc_rest; exact hsl_rc_rest
  have hsl_srk : SliceAt w m1 a hp (S + 1) (rc.senderRatchetKey.bytes.toList.flatMap BitCodec.encode) := by
    simpa only [encode_pk_eq] using hsl_rc_parts.left
  have hsl_ck : SliceAt w m1 a hp (S + 257)
      (BitCodec.encode rc.chainKey ++ (BitCodec.encode rc.messageKeys ++ (BitCodec.encode rcs ++ tail))) := by
    simpa [encode_pk_len, Nat.add_assoc] using hsl_rc_parts.right
  let S_mks := S + 257 + (BitCodec.encode rc.chainKey).length
  have hsl_mks : SliceAt w m1 a hp S_mks (BitCodec.encode rc.messageKeys ++ (BitCodec.encode rcs ++ tail)) := hsl_ck.right
  have hfS1 : Fits w (S + 1) := fits_mono hsl_rc_rest.1 (by omega)
  have hrc_len_eq : (BitCodec.encode rc).length = 256 + (BitCodec.encode rc.chainKey).length + (BitCodec.encode rc.messageKeys).length := by
    rw [encode_receiverChain_eq, List.length_append, List.length_append, encode_pk_len]; omega
  have hmks_pos : 1 ≤ (BitCodec.encode rc.messageKeys).length := by cases rc.messageKeys <;> simp [encode_list_nil, encode_list_cons]
  have hS_next_eq : (S_mks + ((BitCodec.encode rc.messageKeys).length - 1)) + 1 = S + 1 + (BitCodec.encode rc).length := by
    dsimp only [S_mks]; omega
  have hfh15 : Fits w (hp + 15) := fits_mono hfh (by omega)
  let armE2 := rdBitCode ++ mkEmitLoop (oC + 661) ++ [.const u5 1, .bin .add xS xS u5] ++ rdBitCode
  let armT2 : List (RAMInstr numRegs) := [.const u1 0] ++ stScr 3 u1 ++ rdBitCode
  obtain ⟨hbHdr, hbs1⟩ := blkSplit (oB := oC + 184)
    (by unfold chainLoopBody at hb; simpa only [armE2, armT2, List.append_assoc] using hb :
      BlockAt p oC (((ldScr 3 u2 ++ [.const u4 1]) ++ iteCode (.eq u2 u4) (chainHdrRecv (oC + 5)) (chainHdrSender (oC + 79)) (oC + 4)) ++
        (emitPack3Raw32Code 0x0a#8 0x21#8 0x05#8 (oC + 184) ++
          ((skCkSetup (oC + 311) ++ skCkLoop (oC + 335)) ++
            ((ldScr 3 u2 ++ [.const u4 1]) ++ iteCode (.eq u2 u4) armE2 armT2 (oC + 651)))))) (by simp)
  obtain ⟨hbP3, hbs2⟩ := blkSplit (oB := oC + 311) hbs1 (by simp)
  obtain ⟨hbSkCk, hbTail⟩ := blkSplit (oB := oC + 647) hbs2 (by simp)
  let xs1 := xs ++ (0x3a#8 :: leb ((rcWireBody rc).length % 2 ^ 64))
  let xs2 := xs1 ++ ([0x0a#8, 0x21#8, 0x05#8] ++ rc.senderRatchetKey.bytes.toList)
  let xs3 := xs2 ++ rcCkWire rc.chainKey
  let outMks := (rc.messageKeys.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten
  have hxs3_out_eq : xs3 ++ outMks = xs ++ lenFld 0x3a#8 (rcWireBody rc) := by
    have hbody_eq : ([0x0a#8, 0x21#8, 0x05#8] ++ rc.senderRatchetKey.bytes.toList) ++ rcCkWire rc.chainKey ++ outMks = rcWireBody rc := by
      dsimp only [outMks]; unfold rcWireBody rcCkWire; cases rc.chainKey <;> rfl
    calc xs3 ++ outMks
      _ = xs ++ ((0x3a#8 :: leb ((rcWireBody rc).length % 2 ^ 64)) ++
            (([0x0a#8, 0x21#8, 0x05#8] ++ rc.senderRatchetKey.bytes.toList) ++ rcCkWire rc.chainKey ++ outMks)) := by
          dsimp only [xs3, xs2, xs1]; simp only [List.cons_append, List.append_assoc]
      _ = xs ++ lenFld 0x3a#8 (rcWireBody rc) := by rw [hbody_eq, lenFld]
  have hlen_xs_le : xs.length ≤ xs3.length := by dsimp only [xs3, xs2, xs1]; simp only [List.length_append]; omega
  obtain ⟨rest_mks, hsl_mks_tag⟩ := slice_list_tag hsl_mks
  obtain ⟨rest_rcs, hsl_rcs_tag⟩ := slice_list_tag hsl_rcs
  refine recParam0 fun c0 => ?_
  let P0 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepNo26 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 6) = q ∧ c.data.regs xS = S
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs1 c ∧ KeepNo26 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 6) = q + 3 ∧ c.data.regs xS = S + 1
  let M2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs2 c ∧ KeepNo26 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 6) = q + 3 ∧
    c.data.regs xA = a ∧ c.data.regs xS = S + 257
  let M3 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs3 c ∧ KeepNo26 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 6) = q + 3 ∧
    c.data.regs xA = a ∧ c.data.regs xS = S_mks
  have dHdr : ∃ g, DetB (spec := spec) w M p oC 184 P0 g (fun _ c => M1 c) 566 :=
    recScrIteF (val := 0) (tE := 560) hbHdr hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide)
      (by decide) hfh15 (by decide) (fun _ ⟨hR, _, _, hs3, _, _⟩ => ⟨hR, hs3⟩)
      (fun _ _ ⟨_, hK, hs1, hs3, hs6, hxS⟩ hR' hm' hreg =>
        ⟨hR', hK.trans (keepNo26_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
         (congrFun hm' _).trans hs6, (hreg xS (by decide) (by decide) (by decide)).trans hxS⟩)
      (fun hbE => recLiftQ (chainHdrRecv_det (spec := spec) (M := M) (oC + 5) hbE fp hp q S (rcWireBody rc).length m1 q0 isB xs hw hfh hfS1 (by omega) hq0_eq)
        (fun _ ⟨hR, _, _, _, hs6, hxS⟩ => ⟨hR, hs6, hxS⟩)
        (fun _ _ ⟨_, hK, hs1, hs3, _, _⟩ ⟨hR', hK', hs6', hxS'⟩ =>
          ⟨hR', hK.trans hK', (hK' 1 le_rfl (by decide) (by decide) (by decide)).trans hs1,
           (hK' 3 (by decide) (by decide) (by decide) (by decide)).trans hs3, hs6', hxS'⟩))
      (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) rfl (by simp) (by omega)
  have dP3 := recLiftQ (emitPack3Raw32_det (spec := spec) (M := M) 0x0a#8 0x21#8 0x05#8 (oC + 184)
      hbP3 fp hp a (S + 1) rc.senderRatchetKey.bytes.toList m1 q0 isB xs1 hw rc.senderRatchetKey.bytes.2 hsl_srk hfh)
    (Pre' := M1) (Post := M2) (fun _ ⟨hR, _, hs1, _, _, hxS⟩ => ⟨hR, hs1, hxS⟩)
    (fun _ _ ⟨_, hK, hs1, hs3, hs6, _⟩ ⟨hR', hscr', hxA', hxS'⟩ =>
      ⟨hR', hK.trans (KeepNo26.of_keepScr1 hscr'), (hscr' 1 le_rfl (by decide)).trans hs1,
       (hscr' 3 (by decide) (by decide)).trans hs3, (hscr' 6 (by decide) (by decide)).trans hs6, hxA', by omega⟩)
  have dSkCk := recLiftQ (skCkRecv_det (spec := spec) (M := M) (oC + 311) hbSkCk fp hp a (S + 257)
      rc.chainKey (BitCodec.encode rc.messageKeys ++ (BitCodec.encode rcs ++ tail)) m1 q0 isB xs2 hw hfh hsl_ck)
    (Pre' := M2) (Post := M3) (fun _ ⟨hR, _, hs1, hs3, _, hxA, hxS⟩ => ⟨hR, hs1, hs3, hxA, hxS⟩)
    (fun _ _ ⟨_, hK, hs1, _, hs6, _, _⟩ ⟨hR', hK', hs3', hxA', hxS'⟩ =>
      ⟨hR', fun k hk1 hk16 h2 h6 => (hK' k hk1 hk16 h2).trans (hK k hk1 hk16 h2 h6),
       (hK' 1 le_rfl (by decide) (by decide)).trans hs1, hs3', (hK' 6 (by decide) (by decide) (by decide)).trans hs6, hxA', hxS'⟩)
  let PostF (c' : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB (xs3 ++ outMks) c' ∧ KeepNo26 hp c0 c' ∧
    c'.data.mem (hp + 1) = a ∧ c'.data.mem (hp + 3) = 0 ∧ c'.data.mem (hp + 6) = q + 3 + 2 * rc.messageKeys.length ∧
    c'.data.regs xA = a ∧ c'.data.regs xS = S + 1 + (BitCodec.encode rc).length ∧
    c'.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c'.data.regs u4 = 0
  have dTail : ∃ g, DetB (spec := spec) w M p (oC + 647) 373 M3 g (fun _ c => PostF c)
      (38 * ((recCapBytes - xs3.length) - (recCapBytes - (xs3 ++ outMks).length)) + 1550 * rc.messageKeys.length + 27) :=
    recScrIteF (val := 0) (tE := 38 * ((recCapBytes - xs3.length) - (recCapBytes - (xs3 ++ outMks).length)) + 1550 * rc.messageKeys.length + 21)
      hbTail hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15 (by decide)
      (fun _ ⟨hR, _, _, hs3, _, _, _⟩ => ⟨hR, hs3⟩)
      (fun _ _ ⟨_, hK, hs1, hs3, hs6, hxA, hxS⟩ hR' hm' hreg =>
        ⟨hR', hK.trans (keepNo26_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
         (congrFun hm' _).trans hs6, (hreg xA (by decide) (by decide) (by decide)).trans hxA,
         (hreg xS (by decide) (by decide) (by decide)).trans hxS⟩)
      (fun hbE => by
        obtain ⟨hbRB1, hbe1⟩ := blkSplit (oB := oC + 661) (by simpa only [armE2, List.append_assoc] using hbE :
          BlockAt p (oC + 652) (rdBitCode ++ (mkEmitLoop (oC + 661) ++ ([.const u5 1, .bin .add xS xS u5] ++ rdBitCode)))) (by simp)
        obtain ⟨hbMk, hbe2⟩ := blkSplit (oB := oC + 995) hbe1 (by simp)
        obtain ⟨hbInc, hbRB2⟩ := blkSplit (oB := oC + 997) hbe2 (by simp)
        have e1 := detLiftEx (rec_rdBit_det (spec := spec) (M := M) (oC + 652) a S_mks hbRB1 fp hp m1 q0 isB
            (!rc.messageKeys.isEmpty) rest_mks xs3 hw hfh hsl_mks_tag)
          (Pre' := M3) (Post := fun c => M3 c ∧ c.data.regs u3 = (if rc.messageKeys.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0)
          (fun _ ⟨hR, _, _, _, _, hxA, hxS⟩ => ⟨hR, hxA, hxS⟩)
          (fun _ _ ⟨_, hK, hs1, hs3, hs6, hxA, hxS⟩ ⟨hR', hm', hKr', hu3', hu4'⟩ =>
            ⟨⟨hR', hK.trans (keepNo26_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
              (congrFun hm' _).trans hs6, (hKr' xA (by decide)).trans hxA, (hKr' xS (by decide)).trans hxS⟩,
             hu3'.trans (bool_not_isEmpty_toNat rc.messageKeys), hu4'⟩)
        have e2 := recLiftQ (mkEmitLoop_det (spec := spec) (M := M) (oC + 661) hbMk fp hp a m1 q0 isB
            (BitCodec.encode rcs ++ tail) hw hfh rc.messageKeys (q + 3) S_mks xs3 hmk_tbl (by omega) hsl_mks)
          (Pre' := fun c => M3 c ∧ c.data.regs u3 = (if rc.messageKeys.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0)
          (Post := fun c => RecOutSt w fp hp m1 q0 isB (xs3 ++ outMks) c ∧ KeepNo26 hp c0 c ∧
            c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 6) = q + 3 + 2 * rc.messageKeys.length ∧
            c.data.regs xA = a ∧ c.data.regs xS = S_mks + ((BitCodec.encode rc.messageKeys).length - 1))
          (fun _ ⟨⟨hR, _, hs1, _, hs6, hxA, hxS⟩, hu3, hu4⟩ => ⟨hR, hs1, hs6, hxA, hxS, hu3, hu4⟩)
          (fun _ _ ⟨⟨_, hK, _, hs3, _, _, _⟩, _, _⟩ ⟨hR', hK', hs1', hs6', hxA', hxS'⟩ =>
            ⟨hR', hK.trans hK', hs1', (hK' 3 (by decide) (by decide) (by decide) (by decide)).trans hs3, hs6', hxA', hxS'⟩)
        have e3 := detLiftEx (recAdvXS_det (spec := spec) (M := M) (oC + 995) 1 (S_mks + ((BitCodec.encode rc.messageKeys).length - 1)) hbInc fp hp m1 q0 isB
            (xs3 ++ outMks) (fits_64 hw (by decide)) (by rw [hS_next_eq]; exact fits_mono hsl_rcs.1 (by omega)))
          (Pre' := fun c => RecOutSt w fp hp m1 q0 isB (xs3 ++ outMks) c ∧ KeepNo26 hp c0 c ∧
            c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 6) = q + 3 + 2 * rc.messageKeys.length ∧
            c.data.regs xA = a ∧ c.data.regs xS = S_mks + ((BitCodec.encode rc.messageKeys).length - 1))
          (Post := fun c => RecOutSt w fp hp m1 q0 isB (xs3 ++ outMks) c ∧ KeepNo26 hp c0 c ∧
            c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 6) = q + 3 + 2 * rc.messageKeys.length ∧
            c.data.regs xA = a ∧ c.data.regs xS = S + 1 + (BitCodec.encode rc).length)
          (fun _ ⟨hR, _, _, _, _, _, hxS⟩ => ⟨hR, hxS⟩)
          (fun _ _ ⟨_, hK, hs1, hs3, hs6, hxA, _⟩ ⟨hR', hm', hxS', hreg⟩ =>
            ⟨hR', hK.trans (keepNo26_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
             (congrFun hm' _).trans hs6, (hreg xA (by decide) (by decide)).trans hxA, hxS'.trans hS_next_eq⟩)
        have e4 := detLiftEx (rec_rdBit_det (spec := spec) (M := M) (oC + 997) a (S + 1 + (BitCodec.encode rc).length)
            hbRB2 fp hp m1 q0 isB (!rcs.isEmpty) rest_rcs (xs3 ++ outMks) hw hfh hsl_rcs_tag)
          (Pre' := fun c => RecOutSt w fp hp m1 q0 isB (xs3 ++ outMks) c ∧ KeepNo26 hp c0 c ∧
            c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 6) = q + 3 + 2 * rc.messageKeys.length ∧
            c.data.regs xA = a ∧ c.data.regs xS = S + 1 + (BitCodec.encode rc).length)
          (Post := PostF) (fun _ ⟨hR, _, _, _, _, hxA, hxS⟩ => ⟨hR, hxA, hxS⟩)
          (fun _ _ ⟨_, hK, hs1, hs3, hs6, hxA, hxS⟩ ⟨hR', hm', hKr', hu3', hu4'⟩ =>
            ⟨hR', hK.trans (keepNo26_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
             (congrFun hm' _).trans hs6, (hKr' xA (by decide)).trans hxA, (hKr' xS (by decide)).trans hxS,
             hu3'.trans (bool_not_isEmpty_toNat rcs), hu4'⟩)
        exact detSeqEx (detSeqEx (detSeqEx e1 e2 rfl rfl le_rfl) e3 rfl rfl le_rfl) e4 rfl rfl (by dsimp only [outMks]; omega))
      (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
      (by simp [armE2]) (by simp [armE2, armT2]) (by omega)
  exact detMonoEx (detSeqEx (detSeqEx (detSeqEx dHdr dP3 rfl rfl le_rfl) dSkCk rfl rfl le_rfl) dTail rfl rfl (by rw [hxs3_out_eq]; omega))
    (fun _ ⟨⟨hR, hs1, hs3, hs6, _, hxS⟩, hc0⟩ => by subst hc0; exact ⟨hR, KeepNo26.refl hp _, hs1, hs3, hs6, hxS⟩)
    (fun _ _ _ ⟨hR, hr⟩ => ⟨hxs3_out_eq ▸ hR, hr⟩) le_rfl

/-- `chainLoop` spec for `s3 = 0` over any `rcs : List ReceiverChain` (`1022` instrs). -/
private theorem chainLoop_rcs_det (oL : Nat) (hb : BlockAt p oL (chainLoop oL))
    (fp hp a : Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (tail : List Bool)
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020)) :
    ∀ (rcs : List ReceiverChain) (q S : Nat) (xs : List (BitVec 8)),
      RcTableAt m1 q S rcs →
      q + tblSize rcs ≤ hp →
      SliceAt w m1 a hp S (BitCodec.encode rcs ++ tail) →
      let outRcs := (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten
      ∃ g, DetB (spec := spec) w M p oL 1022
        (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
          c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 6) = q ∧
          c.data.regs xA = a ∧ c.data.regs xS = S ∧
          c.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0)
        g
        (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ outRcs) c' ∧
          KeepNo26 hp c c' ∧
          c'.data.mem (hp + 1) = a ∧ c'.data.mem (hp + 3) = 0 ∧
          c'.data.regs xA = a ∧ c'.data.regs xS = S + ((BitCodec.encode rcs).length - 1))
        (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outRcs).length)) +
          775 * rcsIoSum rcs + 1)
  | [], q, S, xs, _, _, _ => by
    obtain ⟨hbr, _, _⟩ := loop_parts 1020 hb
    refine recParam0 fun c0 => detMonoEx
      (recLDone (fp := fp) (hp := hp) (m1 := m1) (q0 := q0) (isB := isB) (xs := xs)
        (R := fun c => KeepNo26 hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧
          c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs u3 = 0 ∧ c.data.regs u4 = 0)
        hbr (fun _ _ ⟨_, _, _, _, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4]))
      (fun _ ⟨⟨hR, hs1, hs3, _, hxA, hxS, hu3, hu4⟩, hc0⟩ => by subst hc0; exact ⟨hR, KeepNo26.refl hp _, hs1, hs3, hxA, hxS, hu3, hu4⟩)
      (fun _ _ _ ⟨hR, hK, hs1, hs3, hxA, hxS, _, _⟩ => ⟨by simpa using hR, hK, hs1, hs3, hxA, by simpa [encode_list_nil] using hxS⟩)
      (by simp [rcsIoSum])
  | rc :: rcs, q, S, xs, ⟨hq0_eq, _, _, hmk_tbl, hrc_rest⟩, hq_le, hsl => by
    obtain ⟨hbr, hbB, hj⟩ := loop_parts 1020 hb
    simp only [tblSize] at hq_le
    let out1 := lenFld 0x3a#8 (rcWireBody rc); let outRest := (rcs.map fun r => lenFld 0x3a#8 (rcWireBody r)).flatten
    let q_next := q + 3 + 2 * rc.messageKeys.length; let S_next := S + 1 + (BitCodec.encode rc).length
    have hsl_rest : SliceAt w m1 a hp S_next (BitCodec.encode rcs ++ tail) := by
      rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl
      exact (by simpa [List.length_singleton] using hsl.right : SliceAt w m1 a hp (S + 1) (BitCodec.encode rc ++ (BitCodec.encode rcs ++ tail))).right
    have hrem_mid : recCapBytes - ((xs ++ out1) ++ outRest).length ≤ recCapBytes - (xs ++ out1).length ∧
        recCapBytes - (xs ++ out1).length ≤ recCapBytes - xs.length := by simp only [List.length_append]; omega
    have henc_pos : 1 ≤ (BitCodec.encode rcs).length := by cases rcs <;> simp [encode_list_nil, encode_list_cons]
    have hmks_io := two_mul_mks_le_io rc.messageKeys
    refine recParam0 fun c0 => ?_
    let R0 (c : RAMCfg numRegs) : Prop := KeepNo26 hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧
      c.data.mem (hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs u3 = 1 ∧ c.data.regs u4 = 0
    let R1 (c : RAMCfg numRegs) : Prop := KeepNo26 hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧
      c.data.mem (hp + 6) = q_next ∧ c.data.regs xA = a ∧ c.data.regs xS = S_next ∧
      c.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0
    let Post (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB ((xs ++ out1) ++ outRest) c ∧ KeepNo26 hp c0 c ∧
      c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.regs xA = a ∧ c.data.regs xS = S_next + ((BitCodec.encode rcs).length - 1)
    have dB := recLiftQ (chainLoopBody_recv_det (spec := spec) (M := M) (oL + 1) hbB fp hp a q S rc rcs tail m1 q0 isB xs hw hfh (by omega) hq0_eq hmk_tbl hsl)
      (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ R0 c) (Post := fun c => RecOutSt w fp hp m1 q0 isB (xs ++ out1) c ∧ R1 c)
      (fun _ ⟨hR, _, hs1, hs3, hs6, hxA, hxS, _, _⟩ => ⟨hR, hs1, hs3, hs6, hxA, hxS⟩)
      (fun _ _ ⟨_, hK0, _, _, _, _, _, _, _⟩ ⟨hR', hK', hs1', hs3', hs6', hxA', hxS', hu3', hu4'⟩ =>
        ⟨hR', hK0.trans hK', hs1', hs3', hs6', hxA', hxS', hu3', hu4'⟩)
    have dR := recLiftQ (chainLoop_rcs_det oL hb fp hp a m1 q0 isB tail hw hfh rcs q_next S_next (xs ++ out1) hrc_rest (by omega) hsl_rest)
      (Pre' := fun c => RecOutSt w fp hp m1 q0 isB (xs ++ out1) c ∧ R1 c) (Post := Post)
      (fun _ ⟨hR, _, hs1, hs3, hs6, hxA, hxS, hu3, hu4⟩ => ⟨hR, hs1, hs3, hs6, hxA, hxS, hu3, hu4⟩)
      (fun _ _ ⟨_, hK0, _, _, _, _, _, _, _⟩ ⟨hR', hK', hs1', hs3', hxA', hxS'⟩ => ⟨hR', hK0.trans hK', hs1', hs3', hxA', hxS'⟩)
    exact detMonoEx (recLStep (R1 := R0) hbr hj (fun _ _ ⟨_, _, _, _, _, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4]) dB dR)
      (fun _ ⟨⟨hR, hs1, hs3, hs6, hxA, hxS, hu3, hu4⟩, hc0⟩ => by subst hc0; exact ⟨hR, KeepNo26.refl hp _, hs1, hs3, hs6, hxA, hxS, hu3, hu4⟩)
      (fun _ _ _ ⟨hR, hK, hs1, hs3, hxA, hxS⟩ =>
        ⟨by simpa only [out1, outRest, List.map_cons, List.flatten_cons, List.append_assoc] using hR, hK, hs1, hs3, hxA,
         by dsimp only [S_next] at hxS; rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton]; omega⟩)
      (by have hfl_eq : (xs ++ out1) ++ outRest = xs ++ ((rc :: rcs).map fun r => lenFld 0x3a#8 (rcWireBody r)).flatten := by simp [out1, outRest, List.append_assoc]
          rw [← hfl_eq, rcsIoSum]; dsimp only [out1, outRest] at hrem_mid ⊢; omega)

/-- `chainLoopBody` spec for `s3 = 1` (`SenderChain`, `1020` instrs, `7320` steps). -/
private theorem chainLoopBody_sender_det (oC : Nat) (hb : BlockAt p oC (chainLoopBody oC))
    (fp hp a q S0 : Nat) (sc : SenderChain) (rcs : List ReceiverChain) (tail : List Bool)
    (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hsl : SliceAt w m1 a hp S0 (BitCodec.encode sc ++ (BitCodec.encode rcs ++ tail))) :
    ∃ g, DetB (spec := spec) w M p oC 1020
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 1 ∧ c.data.mem (hp + 6) = q ∧
        c.data.regs xA = a ∧ c.data.regs xS = S0)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ scWireOut (some sc)) c' ∧
        KeepCore hp c c' ∧
        c'.data.mem (hp + 1) = a ∧ c'.data.mem (hp + 3) = 0 ∧ c'.data.mem (hp + 6) = q ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S0 + (BitCodec.encode sc).length ∧
        c'.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c'.data.regs u4 = 0)
      7320 := by
  have hsc_len : (BitCodec.encode sc).length = 800 := by
    rw [encode_senderChain_eq, List.length_append, List.length_append, List.length_append,
      encode_pk_len, encode_privKey_len, encode_bv_length, encode_bv_length]
  have hsl_rcs : SliceAt w m1 a hp (S0 + 800) (BitCodec.encode rcs ++ tail) := by simpa [hsc_len] using hsl.right
  have hsl_sc_parts : SliceAt w m1 a hp S0
      (BitCodec.encode sc.ratchetKey.publicKey ++ (BitCodec.encode sc.ratchetKey.privateKey ++ (BitCodec.encode sc.chainKey ++ (BitCodec.encode rcs ++ tail)))) := by
    rw [encode_senderChain_eq, ← encode_chainKey_eq, List.append_assoc, List.append_assoc] at hsl; exact hsl
  have hsl_pk : SliceAt w m1 a hp S0 (sc.ratchetKey.publicKey.bytes.toList.flatMap BitCodec.encode) := by
    simpa only [encode_pk_eq] using hsl_sc_parts.left
  have hsl_sk_ck : SliceAt w m1 a hp (S0 + 256)
      (BitCodec.encode sc.ratchetKey.privateKey ++ (BitCodec.encode sc.chainKey ++ (BitCodec.encode rcs ++ tail))) := by
    simpa [encode_pk_len] using hsl_sc_parts.right
  have hfh15 : Fits w (hp + 15) := fits_mono hfh (by omega)
  let armE2 := rdBitCode ++ mkEmitLoop (oC + 661) ++ [.const u5 1, .bin .add xS xS u5] ++ rdBitCode
  let armT2 : List (RAMInstr numRegs) := ([.const u1 0] ++ stScr 3 u1) ++ rdBitCode
  obtain ⟨hbHdr, hbs1⟩ := blkSplit (oB := oC + 184)
    (by unfold chainLoopBody at hb; simpa only [armE2, armT2, List.append_assoc] using hb :
      BlockAt p oC (((ldScr 3 u2 ++ [.const u4 1]) ++ iteCode (.eq u2 u4) (chainHdrRecv (oC + 5)) (chainHdrSender (oC + 79)) (oC + 4)) ++
        (emitPack3Raw32Code 0x0a#8 0x21#8 0x05#8 (oC + 184) ++
          (skCkSetup (oC + 311) ++ (skCkLoop (oC + 335) ++
            ((ldScr 3 u2 ++ [.const u4 1]) ++ iteCode (.eq u2 u4) armE2 armT2 (oC + 651))))))) (by simp)
  obtain ⟨hbP3, hbs2⟩ := blkSplit (oB := oC + 311) hbs1 (by simp)
  obtain ⟨hbSet, hbs3⟩ := blkSplit (oB := oC + 335) hbs2 (by simp)
  obtain ⟨hbSkCk, hbTail⟩ := blkSplit (oB := oC + 647) hbs3 (by simp)
  let xs1 := xs ++ [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat)]
  let xs2 := xs1 ++ ([0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList)
  let outSkCk := ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++
    ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++
      u32Fld 0x08#8 sc.chainKey.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key))
  let xs3 := xs2 ++ outSkCk
  have hxs3_eq : xs3 = xs ++ scWireOut (some sc) := by
    simp only [xs3, xs2, xs1, outSkCk, scWireOut, List.cons_append, List.nil_append, List.append_assoc]
  obtain ⟨rest_rcs, hsl_rcs_tag⟩ := slice_list_tag hsl_rcs
  refine recParam0 fun c0 => ?_
  let P0 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepNo2 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 1 ∧ c.data.mem (hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S0
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs1 c ∧ KeepNo2 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 1 ∧ c.data.mem (hp + 6) = q ∧ c.data.regs xS = S0
  let M2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs2 c ∧ KeepNo2 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 1 ∧ c.data.mem (hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S0 + 256
  let M3 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs2 c ∧ KeepNo2 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = 0 ∧ c.data.mem (hp + 3) = 1 ∧ c.data.mem (hp + 6) = q ∧
    c.data.regs xS = S0 + 256 ∧ c.data.regs u1 = 0 ∧ c.data.regs u4 = 2
  let M4 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs3 c ∧ KeepNo2 hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 1 ∧ c.data.mem (hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S0 + 800
  have dHdr : ∃ g, DetB (spec := spec) w M p oC 184 P0 g (fun _ c => M1 c) 226 :=
    recScrIteT (tT := 220) hbHdr hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15
      (fun _ ⟨hR, _, _, hs3, _, _, _⟩ => ⟨hR, hs3⟩)
      (fun _ _ ⟨_, hK, hs1, hs3, hs6, hxA, hxS⟩ hR' hm' hreg =>
        ⟨hR', hK.trans (keepNo2_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
         (congrFun hm' _).trans hs6, (hreg xA (by decide) (by decide) (by decide)).trans hxA,
         (hreg xS (by decide) (by decide) (by decide)).trans hxS⟩)
      (fun hbT => recLiftQ (chainHdrSender_det (spec := spec) (M := M) (oC + 79) hbT fp hp a S0 sc (BitCodec.encode rcs ++ tail) m1 q0 isB xs hw hsl hfh)
        (fun _ ⟨hR, _, _, _, _, hxA, hxS⟩ => ⟨hR, hxA, hxS⟩)
        (fun _ _ ⟨_, hK, hs1, hs3, hs6, _, _⟩ ⟨hR', hscr', hxS'⟩ =>
          ⟨hR', hK.trans (KeepNo2.of_keepScr1 hscr'), (hscr' 1 le_rfl (by decide)).trans hs1,
           (hscr' 3 (by decide) (by decide)).trans hs3, (hscr' 6 (by decide) (by decide)).trans hs6, hxS'⟩))
      (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) rfl rfl (by simp) (by omega)
  have dP3 := recLiftQ (emitPack3Raw32_det (spec := spec) (M := M) 0x0a#8 0x21#8 0x05#8 (oC + 184)
      hbP3 fp hp a S0 sc.ratchetKey.publicKey.bytes.toList m1 q0 isB xs1 hw sc.ratchetKey.publicKey.bytes.2 hsl_pk hfh)
    (Pre' := M1) (Post := M2) (fun _ ⟨hR, _, hs1, _, _, hxS⟩ => ⟨hR, hs1, hxS⟩)
    (fun _ _ ⟨_, hK, hs1, hs3, hs6, _⟩ ⟨hR', hscr', hxA', hxS'⟩ =>
      ⟨hR', hK.trans (KeepNo2.of_keepScr1 hscr'), (hscr' 1 le_rfl (by decide)).trans hs1,
       (hscr' 3 (by decide) (by decide)).trans hs3, (hscr' 6 (by decide) (by decide)).trans hs6, hxA', hxS'⟩)
  have dSet := recLiftQ (skCkSetup_sender_det (spec := spec) (M := M) (oC + 311) hbSet fp hp a (S0 + 256) m1 q0 isB xs2 hw hfh)
    (Pre' := M2) (Post := M3) (fun _ ⟨hR, _, _, hs3, _, hxA, hxS⟩ => ⟨hR, hs3, hxA, hxS⟩)
    (fun _ _ ⟨_, hK, hs1, _, hs6, _, _⟩ ⟨hR', hK', hs2', hs3', _, hxS', hu1', hu4'⟩ =>
      ⟨hR', hK.trans hK', (hK' 1 le_rfl (by decide) (by decide)).trans hs1, hs2', hs3',
       (hK' 6 (by decide) (by decide) (by decide)).trans hs6, hxS', hu1', hu4'⟩)
  have dSkCk := recLiftQ (skCkLoop_sk_ck (spec := spec) (M := M) (oC + 335) hbSkCk fp hp a (S0 + 256) sc.ratchetKey.privateKey sc.chainKey
      (BitCodec.encode rcs ++ tail) m1 q0 isB xs2 hw hsl_sk_ck hfh)
    (Pre' := M3) (Post := M4) (fun _ ⟨hR, _, hs1, hs2, _, _, hxS, hu1, hu4⟩ => ⟨hR, hs1, hs2, hxS, hu1, hu4⟩)
    (fun _ _ ⟨_, hK, hs1, _, hs3, hs6, _, _, _⟩ ⟨hR', hK', hxA', hxS'⟩ =>
      ⟨hR', hK.trans hK', (hK' 1 le_rfl (by decide) (by decide)).trans hs1,
       (hK' 3 (by decide) (by decide) (by decide)).trans hs3, (hK' 6 (by decide) (by decide) (by decide)).trans hs6, hxA', by omega⟩)
  have dTail : ∃ g, DetB (spec := spec) w M p (oC + 647) 373 M4 g
      (fun _ c' => RecOutSt w fp hp m1 q0 isB (xs ++ scWireOut (some sc)) c' ∧ KeepCore hp c0 c' ∧
        c'.data.mem (hp + 1) = a ∧ c'.data.mem (hp + 3) = 0 ∧ c'.data.mem (hp + 6) = q ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S0 + (BitCodec.encode sc).length ∧
        c'.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c'.data.regs u4 = 0) 20 :=
    recScrIteT (tT := 13) hbTail hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15
      (fun _ ⟨hR, _, _, hs3, _, _, _⟩ => ⟨hR, hs3⟩)
      (fun _ _ ⟨_, hK, hs1, hs3, hs6, hxA, hxS⟩ hR' hm' hreg =>
        ⟨hR', hK.trans (keepNo2_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs3,
         (congrFun hm' _).trans hs6, (hreg xA (by decide) (by decide) (by decide)).trans hxA,
         (hreg xS (by decide) (by decide) (by decide)).trans hxS⟩)
      (fun hbT => detMonoEx (zeroScr3RdBit_det (oC + 1007) a (S0 + 800) hbT fp hp q (!rcs.isEmpty) rest_rcs m1 q0 isB xs3 c0 hw hfh hsl_rcs_tag)
        (fun _ ⟨hR, hK, hs1, _, hs6, hxA, hxS⟩ => ⟨hR, hK.toKeepCore, hs1, hs6, hxA, hxS⟩)
        (fun _ _ _ ⟨hR', hK', hs1', hs3', hs6', hxA', hxS', hu3', hu4'⟩ =>
          ⟨hxs3_eq ▸ hR', hK', hs1', hs3', hs6', hxA', hsc_len.symm ▸ hxS', hu3'.trans (bool_not_isEmpty_toNat rcs), hu4'⟩) le_rfl)
      (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (by simp [armE2]) (by simp [armT2]) (by simp [armE2, armT2]) (by omega)
  exact detMonoEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx dHdr dP3 rfl rfl le_rfl) dSet rfl rfl le_rfl) dSkCk rfl rfl le_rfl) dTail rfl rfl (by omega))
    (fun _ ⟨⟨hR, hs1, hs3, hs6, hxA, hxS⟩, hc0⟩ => by subst hc0; exact ⟨hR, KeepNo2.refl hp _, hs1, hs3, hs6, hxA, hxS⟩)
    (fun _ _ _ h => h) le_rfl

/-- Stage B2+B3 spec (`1056` instrs): emits Field 6 (`scWireOut scOpt`) and Field 7 (`ReceiverChain`s)
and advances `xS` to `S_sc + (BitCodec.encode scOpt).length + (BitCodec.encode rcs).length`. -/
theorem segB23_det (o : Nat) (hb : BlockAt p o (segB23Code o))
    (fp hp a q S_sc : Nat) (scOpt : Option SenderChain) (rcs : List ReceiverChain)
    (tail : List Bool) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hq_le : q + tblSize rcs ≤ hp)
    (hrc_tbl : RcTableAt m1 (q) (S_sc + (BitCodec.encode scOpt).length) rcs)
    (hsl : SliceAt w m1 a hp S_sc
      (BitCodec.encode scOpt ++ (BitCodec.encode rcs ++ tail))) :
    let outB23 := scWireOut scOpt ++ (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten
    let S_pend := S_sc + (BitCodec.encode scOpt).length + (BitCodec.encode rcs).length
    ∃ g, DetB (spec := spec) w M p o 1056
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 6) = q ∧
        c.data.regs xA = a ∧ c.data.regs xS = S_sc)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ outB23) c' ∧
        KeepCore hp c c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S_pend)
      (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outB23).length)) +
        775 * rcsIoSum rcs + 7350) := by
  let S_rcs := S_sc + (BitCodec.encode scOpt).length
  have hsl_rcs : SliceAt w m1 a hp S_rcs (BitCodec.encode rcs ++ tail) := hsl.right
  have hsl_pend : SliceAt w m1 a hp (S_rcs + (BitCodec.encode rcs).length) tail := hsl_rcs.right
  have hrcs_pos : 1 ≤ (BitCodec.encode rcs).length := by cases rcs <;> simp [encode_list_nil, encode_list_cons]
  let armE0 : List (RAMInstr numRegs) := [.const u1 1] ++ stScr 3 u1 ++ [.const u3 1, .const u4 0]
  let armT0 : List (RAMInstr numRegs) := ([.const u1 0] ++ stScr 3 u1) ++ rdBitCode
  obtain ⟨hbRB0, hbs1⟩ := blkSplit (oB := o + 9)
    (by unfold segB23Code at hb; simpa only [armE0, armT0, List.append_assoc] using hb :
      BlockAt p o (rdBitCode ++ ([.const u5 1, .bin .add xS xS u5] ++
        (iteCode (.eq u3 u4) armE0 armT0 (o + 11) ++ (chainLoop (o + 32) ++ [.const u5 1, .bin .add xS xS u5]))))) (by simp)
  obtain ⟨hbInc0, hbs2⟩ := blkSplit (oB := o + 11) hbs1 (by simp)
  obtain ⟨hbI0, hbs3⟩ := blkSplit (oB := o + 32) hbs2 (by simp [armE0, armT0])
  obtain ⟨hbLoop, hbEnd⟩ := blkSplit (oB := o + 1054) hbs3 (by simp)
  let bTag := scOpt.isSome; let outRcs := (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten
  have hsl_tag : SliceAt w m1 a hp S_sc ([bTag] ++ ((match scOpt with | none => [] | some sc => BitCodec.encode sc) ++ (BitCodec.encode rcs ++ tail))) := by
    dsimp only [bTag]; cases scOpt with | none => simpa [encode_opt_none] using hsl | some sc => simpa [encode_opt_some, List.append_assoc] using hsl
  refine recParam0 fun c0 => ?_
  let P0 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepCore hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S_sc
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepCore hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S_sc + 1 ∧
    c.data.regs u3 = bTag.toNat ∧ c.data.regs u4 = 0
  have dPre : ∃ g, DetB (spec := spec) w M p o 11 P0 g (fun _ c => M1 c) 11 := by
    have e1 := detLiftEx (rec_rdBit_det (spec := spec) (M := M) o a S_sc hbRB0 fp hp m1 q0 isB bTag _ xs hw hfh hsl_tag)
      (Pre' := P0) (Post := fun c => P0 c ∧ c.data.regs u3 = bTag.toNat ∧ c.data.regs u4 = 0)
      (fun _ ⟨hR, _, _, _, hxA, hxS⟩ => ⟨hR, hxA, hxS⟩)
      (fun _ _ ⟨_, hK, hs1, hs6, hxA, hxS⟩ ⟨hR', hm', hKr', hu3', hu4'⟩ =>
        ⟨⟨hR', hK.trans (keepCore_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs6,
          (hKr' xA (by decide)).trans hxA, (hKr' xS (by decide)).trans hxS⟩, hu3', hu4'⟩)
    have e2 := detLiftEx (recAdvXS_det (spec := spec) (M := M) (o + 9) 1 S_sc hbInc0 fp hp m1 q0 isB xs (fits_64 hw (by decide)) (fits_mono hsl_tag.1 (by simp)))
      (Pre' := fun c => P0 c ∧ c.data.regs u3 = bTag.toNat ∧ c.data.regs u4 = 0) (Post := M1)
      (fun _ ⟨⟨hR, _, _, _, _, hxS⟩, _, _⟩ => ⟨hR, hxS⟩)
      (fun _ _ ⟨⟨_, hK, hs1, hs6, hxA, _⟩, hu3, hu4⟩ ⟨hR', hm', hxS', hreg⟩ =>
        ⟨hR', hK.trans (keepCore_of_mem_eq hm'), (congrFun hm' _).trans hs1, (congrFun hm' _).trans hs6,
         (hreg xA (by decide) (by decide)).trans hxA, hxS', (hreg u3 (by decide) (by decide)).trans hu3,
         (hreg u4 (by decide) (by decide)).trans hu4⟩)
    exact detSeqEx e1 e2 rfl rfl (by omega)
  have dEnd : ∀ xsF, ∃ g, DetB (spec := spec) w M p (o + 1054) 2
      (fun c => RecOutSt w fp hp m1 q0 isB xsF c ∧ KeepCore hp c0 c ∧
        c.data.regs xA = a ∧ c.data.regs xS = S_rcs + ((BitCodec.encode rcs).length - 1)) g
      (fun _ c' => RecOutSt w fp hp m1 q0 isB xsF c' ∧ KeepCore hp c0 c' ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S_rcs + (BitCodec.encode rcs).length) 2 := fun xsF =>
    detLiftEx (recAdvXS_det (spec := spec) (M := M) (o + 1054) 1 (S_rcs + ((BitCodec.encode rcs).length - 1)) hbEnd fp hp m1 q0 isB xsF
        (fits_64 hw (by decide)) (by rw [show S_rcs + ((BitCodec.encode rcs).length - 1) + 1 = S_rcs + (BitCodec.encode rcs).length by omega]; exact fits_mono hsl_pend.1 (by omega)))
      (fun _ ⟨hR, _, _, hxS⟩ => ⟨hR, hxS⟩)
      (fun _ _ ⟨_, hK, hxA, _⟩ ⟨hR', hm', hxS', hreg⟩ =>
        ⟨hR', hK.trans (keepCore_of_mem_eq hm'), (hreg xA (by decide) (by decide)).trans hxA, by omega⟩)
  cases hsc : scOpt with
  | none =>
    have hS_rcs_eq : S_rcs = S_sc + 1 := by simp [S_rcs, hsc, encode_opt_none]
    obtain ⟨rest_rcs, hsl_rcs_tag⟩ := slice_list_tag hsl_rcs
    let M2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepCore hp c0 c ∧
      c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 6) = q ∧
      c.data.regs xA = a ∧ c.data.regs xS = S_rcs ∧ c.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0
    have dI0 : ∃ g, DetB (spec := spec) w M p (o + 11) 21 M1 g (fun _ c => M2 c) 15 :=
      recIteT (PreT := M1) (ot := o + 19) (lt := 13) (tT := 13) hbI0
        (fun _ _ ⟨_, _, _, _, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4, bTag, hsc])
        (fun hbT => detMonoEx (zeroScr3RdBit_det (o + 19) a S_rcs hbT fp hp q (!rcs.isEmpty) rest_rcs m1 q0 isB xs c0 hw hfh hsl_rcs_tag)
          (fun _ ⟨hR, hK, hs1, hs6, hxA, hxS, _, _⟩ => ⟨hR, hK, hs1, hs6, hxA, hxS.trans hS_rcs_eq.symm⟩)
          (fun _ _ _ ⟨hR', hK', hs1', hs3', hs6', hxA', hxS', hu3', hu4'⟩ =>
            ⟨hR', hK', hs1', hs3', hs6', hxA', hxS', hu3'.trans (bool_not_isEmpty_toNat rcs), hu4'⟩) le_rfl)
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (by simp [armE0]) (by simp [armT0]) (by simp [armE0, armT0]) (by omega)
    have dLp := recLiftQ (chainLoop_rcs_det (spec := spec) (M := M) (o + 32) hbLoop fp hp a m1 q0 isB tail hw hfh rcs q S_rcs xs hrc_tbl hq_le hsl_rcs)
      (Pre' := M2) (Post := fun c => RecOutSt w fp hp m1 q0 isB (xs ++ outRcs) c ∧ KeepCore hp c0 c ∧
        c.data.regs xA = a ∧ c.data.regs xS = S_rcs + ((BitCodec.encode rcs).length - 1))
      (fun _ ⟨hR, _, hs1, hs3, hs6, hxA, hxS, hu3, hu4⟩ => ⟨hR, hs1, hs3, hs6, hxA, hxS, hu3, hu4⟩)
      (fun _ _ ⟨_, hK, _, _, _, _, _, _, _⟩ ⟨hR', hK', _, _, hxA', hxS'⟩ => ⟨hR', hK.trans hK'.toKeepCore, hxA', hxS'⟩)
    exact detMonoEx (detSeqEx (detSeqEx (detSeqEx dPre dI0 rfl rfl le_rfl) dLp rfl rfl le_rfl) (dEnd (xs ++ outRcs)) rfl rfl (by simp only [scWireOut, List.nil_append]; omega))
      (fun _ ⟨⟨hR, hs1, hs6, hxA, hxS⟩, hc0⟩ => by subst hc0; exact ⟨hR, KeepCore.refl hp _, hs1, hs6, hxA, hxS⟩)
      (fun _ _ _ ⟨hR, hr⟩ => ⟨by simpa [scWireOut] using hR, by simpa [S_rcs, hsc] using hr⟩) le_rfl
  | some sc =>
    have hsl_sc : SliceAt w m1 a hp (S_sc + 1) (BitCodec.encode sc ++ (BitCodec.encode rcs ++ tail)) := by
      rw [hsc, encode_opt_some, List.append_assoc] at hsl; simpa [List.length_singleton] using hsl.right
    have hS_rcs_eq : S_sc + 1 + (BitCodec.encode sc).length = S_rcs := by
      simp only [S_rcs, hsc, encode_opt_some, List.length_append, List.length_singleton]; omega
    let xsSc := xs ++ scWireOut (some sc)
    have hxsSc_len : xs.length ≤ xsSc.length := by dsimp only [xsSc]; simp only [List.length_append]; omega
    let M2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepCore hp c0 c ∧
      c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 1 ∧ c.data.mem (hp + 6) = q ∧
      c.data.regs xA = a ∧ c.data.regs xS = S_sc + 1 ∧ c.data.regs u3 = 1 ∧ c.data.regs u4 = 0
    let M3 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xsSc c ∧ KeepCore hp c0 c ∧
      c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 6) = q ∧
      c.data.regs xA = a ∧ c.data.regs xS = S_rcs ∧ c.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0
    let M4 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB (xsSc ++ outRcs) c ∧ KeepCore hp c0 c ∧
      c.data.regs xA = a ∧ c.data.regs xS = S_rcs + ((BitCodec.encode rcs).length - 1)
    have dI0 : ∃ g, DetB (spec := spec) w M p (o + 11) 21 M1 g (fun _ c => M2 c) 8 :=
      recIteF (PreE := M1) (tE := 6) hbI0
        (fun _ _ ⟨_, _, _, _, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4, bTag, hsc])
        (fun hbE => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) armE0 (o + 12) hbE).mono'
          (fun _ ⟨hR, _⟩ => by det_simp [armE0, stScr, hR.1.2.2.1]; exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), fits_64 hw (by decide)⟩)
          (fun c1 _ ⟨hR, hK, hs1, hs6, hxA, hxS, _, _⟩ _ => by
            have hm : (execs armE0 c1).data.mem = Function.update c1.data.mem (hp + 3) 1 := by det_simp [armE0, stScr, hR.1.2.2.1]
            exact ⟨recOutSt_of_scr_keep hR (by rfl) (fun z hz => by rw [hm, Function.update_of_ne (by omega)]),
              hK.trans (keepCore_upd (.inr (.inl rfl)) hm), by rw [hm, Function.update_of_ne (by omega)]; exact hs1,
              by rw [hm, Function.update_self], by rw [hm, Function.update_of_ne (by omega)]; exact hs6,
              by det_simp [armE0, stScr, hxA], by det_simp [armE0, stScr, hxS], by det_simp [armE0, stScr], by det_simp [armE0, stScr]⟩) le_rfl⟩)
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
        (by simp [armE0]) (by simp [armE0, armT0]) (by omega)
    obtain ⟨hbrL, hbBL, hjL⟩ := loop_parts 1020 hbLoop
    have dBS := recLiftQ (chainLoopBody_sender_det (spec := spec) (M := M) (o + 33) hbBL fp hp a q (S_sc + 1) sc rcs tail m1 q0 isB xs hw hfh hsl_sc)
      (Pre' := M2) (Post := M3) (fun _ ⟨hR, _, hs1, hs3, hs6, hxA, hxS, _, _⟩ => ⟨hR, hs1, hs3, hs6, hxA, hxS⟩)
      (fun _ _ ⟨_, hK, _, _, _, _, _, _, _⟩ ⟨hR', hK', hs1', hs3', hs6', hxA', hxS', hu3', hu4'⟩ =>
        ⟨hR', hK.trans hK', hs1', hs3', hs6', hxA', hxS'.trans hS_rcs_eq, hu3', hu4'⟩)
    have dLR := recLiftQ (chainLoop_rcs_det (spec := spec) (M := M) (o + 32) hbLoop fp hp a m1 q0 isB tail hw hfh rcs q S_rcs xsSc hrc_tbl hq_le hsl_rcs)
      (Pre' := M3) (Post := M4) (fun _ ⟨hR, _, hs1, hs3, hs6, hxA, hxS, hu3, hu4⟩ => ⟨hR, hs1, hs3, hs6, hxA, hxS, hu3, hu4⟩)
      (fun _ _ ⟨_, hK, _, _, _, _, _, _, _⟩ ⟨hR', hK', _, _, hxA', hxS'⟩ => ⟨hR', hK.trans hK'.toKeepCore, hxA', hxS'⟩)
    have dLp := recLStep (R1 := fun c => KeepCore hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 1 ∧
        c.data.mem (hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S_sc + 1 ∧ c.data.regs u3 = 1 ∧ c.data.regs u4 = 0)
      (R2 := fun c => KeepCore hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = 0 ∧
        c.data.mem (hp + 6) = q ∧ c.data.regs xA = a ∧ c.data.regs xS = S_rcs ∧ c.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0)
      hbrL hjL (fun _ _ ⟨_, _, _, _, _, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4]) dBS dLR
    exact detMonoEx (detSeqEx (detSeqEx (detSeqEx dPre dI0 rfl rfl le_rfl) dLp rfl rfl le_rfl) (dEnd (xsSc ++ outRcs)) rfl rfl
        (by have hfl_eq : xsSc ++ outRcs = xs ++ (scWireOut (some sc) ++ outRcs) := by simp [xsSc, List.append_assoc]
            rw [hfl_eq]; dsimp only [outRcs]; omega))
      (fun _ ⟨⟨hR, hs1, hs6, hxA, hxS⟩, hc0⟩ => by subst hc0; exact ⟨hR, KeepCore.refl hp _, hs1, hs6, hxA, hxS⟩)
      (fun _ _ _ ⟨hR, hr⟩ => ⟨by simpa only [xsSc, List.append_assoc] using hR, by simpa [S_rcs, hsc] using hr⟩) le_rfl

/-- Optional `0x08 :: leb u` length and bytes for `preKeyId` inside Field 9. -/
@[expose] def opkWireLen : Option Nat → Nat
  | none => 0
  | some u => 1 + lebLen u

@[expose] def opkWireOut : Option Nat → List (BitVec 8)
  | none => []
  | some u => 0x08#8 :: leb u

@[simp] theorem opkWireOut_length (o : Option Nat) : (opkWireOut o).length = opkWireLen o := by
  cases o <;> simp [opkWireOut, opkWireLen, lebLen, Nat.add_comm]

/-- Wire bytes for Field 9 (`pendingPreKey`). -/
@[expose] def pendWireOut (isB pend : Bool) (spkU : Nat) (opkOpt : Option Nat)
    (ek32 : List (BitVec 8)) : List (BitVec 8) :=
  if pend then
    let opkB := if isB then [] else opkWireOut opkOpt
    let spkB := if isB then [] else i32Fld 0x18#8 spkU
    [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++
      opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ spkB
  else []

/-- Wire bytes for Field 14 (`kyberPreKey`). -/
@[expose] def kybWireOut (isB pend : Bool) (pqspkU : Nat)
    (kem1568 : List (BitVec 8)) : List (BitVec 8) :=
  if pend && !isB then
    lenFld 0x72#8 (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568))
  else []

/-- `pendLenAlice` spec (`53` instrs, `185` steps). -/
private theorem pendLenAlice_det (oL : Nat) (hb : BlockAt p oL (pendLenAlice oL))
    (fp hp spkU : Nat) (opkOpt : Option Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool)
    (xs : List (BitVec 8)) (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hspk : spkU < 2 ^ 32) (hopk : ∀ u, opkOpt = some u → u < 2 ^ 32) :
    ∃ g, DetB (spec := spec) w M p oL 53
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 11) = spkU ∧
        c.data.mem (hp + 12) = (if opkOpt.isSome then 1 else 0) ∧
        c.data.mem (hp + 13) = opkOpt.getD 0)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs c' ∧
        c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = opkWireLen opkOpt + i32FldLen spkU)
      185 := by
  let armOpk := ldScr 13 xA ++ lebLenCode (oL + 8) ++ [.const u4 1, .bin .add xF u3 u4]
  have hfh15 : Fits w (hp + 15) := fits_mono hfh (by omega)
  obtain ⟨hbOpk, hbs1⟩ := blkSplit (oB := oL + 22)
    (by unfold pendLenAlice at hb; simpa only [armOpk, List.append_assoc] using hb :
      BlockAt p oL (((ldScr 12 u2 ++ [.const u4 0]) ++ iteCode (.eq u2 u4) armOpk [.const xF 0] (oL + 4)) ++
        (ldScr 11 xA ++ (i32FldLenCode (oL + 25) ++ [.bin .add u3 xF u3])))) (by simp [armOpk])
  obtain ⟨hbLd11, hbs2⟩ := blkSplit (oB := oL + 25) hbs1 (by simp)
  obtain ⟨hbI32, hbAdd⟩ := blkSplit (oB := oL + 52) hbs2 (by simp)
  have hopkLen_le : opkWireLen opkOpt ≤ 6 := by
    cases ho : opkOpt with
    | none => simp [opkWireLen]
    | some u => simp only [opkWireLen]; have := lebLen_u32 (hopk u ho); omega
  have hspkLen_le := i32FldLen_le_11 hspk
  refine recParam0 fun c0 => ?_
  let P0 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
    c.data.mem (hp + 11) = spkU ∧ c.data.mem (hp + 12) = (if opkOpt.isSome then 1 else 0) ∧
    c.data.mem (hp + 13) = opkOpt.getD 0
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
    c.data.mem (hp + 11) = spkU ∧ c.data.regs xF = opkWireLen opkOpt
  let M2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
    c.data.regs xA = spkU ∧ c.data.regs xF = opkWireLen opkOpt
  let M3 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
    c.data.regs xF = opkWireLen opkOpt ∧ c.data.regs u3 = i32FldLen spkU
  have dOpk : ∃ g, DetB (spec := spec) w M p oL 22 P0 g (fun _ c => M1 c) 80 := by
    cases ho : opkOpt with
    | none =>
      exact recScrIteT (tT := 1) hbOpk hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15
        (fun _ ⟨hR, _, _, hs12, _⟩ => ⟨hR, by simpa [ho] using hs12⟩)
        (fun _ _ ⟨_, hm, hs11, hs12, hs13⟩ hR' hm' _ => ⟨hR', hm'.trans hm, (congrFun hm' _).trans hs11,
          (congrFun hm' _).trans hs12, (congrFun hm' _).trans hs13⟩)
        (fun hbT => detLiftEx (recConst_det (spec := spec) (M := M) (oL + 21) xF 0 hbT fp hp m1 q0 isB xs (fits_64 hw (by decide)) (by decide))
          (fun _ h => h.1) (fun _ _ ⟨_, hm, hs11, _, _⟩ ⟨hR', hm', hxF', _⟩ =>
            ⟨hR', hm'.trans hm, (congrFun hm' _).trans hs11, by simpa [ho, opkWireLen] using hxF'⟩))
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (by simp [armOpk]) rfl (by simp [armOpk]) (by omega)
    | some u =>
      have hu32 := hopk u ho; have hleb5 := lebLen_u32 hu32
      refine recScrIteF (val := 1) (tE := 70) hbOpk hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide)
        (by decide) hfh15 (by decide)
        (fun _ ⟨hR, _, _, hs12, _⟩ => ⟨hR, by simpa [ho] using hs12⟩)
        (fun _ _ ⟨_, hm, hs11, hs12, hs13⟩ hR' hm' _ => ⟨hR', hm'.trans hm, (congrFun hm' _).trans hs11,
          (congrFun hm' _).trans hs12, (congrFun hm' _).trans hs13⟩)
        (fun hbE => by
          obtain ⟨hbL13, hbE1⟩ := blkSplit (oB := oL + 8) (by simpa only [armOpk, List.append_assoc] using hbE :
            BlockAt p (oL + 5) (ldScr 13 xA ++ (lebLenCode (oL + 8) ++ [.const u4 1, .bin .add xF u3 u4]))) (by simp)
          obtain ⟨hbLeb, hbIncF⟩ := blkSplit (oB := oL + 18) hbE1 (by simp)
          have d1 := detLiftEx (recLdScr_det (spec := spec) (M := M) (oL + 5) 13 xA hbL13 fp hp m1 q0 isB xs hw (by decide) (by decide) (by decide) hfh15)
            (Pre' := P0) (Post := fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
              c.data.mem (hp + 11) = spkU ∧ c.data.regs xA = u)
            (fun _ h => h.1)
            (fun _ _ ⟨_, hm, hs11, _, hs13⟩ ⟨hR', hm', hxA', _⟩ =>
              ⟨hR', hm'.trans hm, (congrFun hm' _).trans hs11, hxA'.trans (by simpa [ho] using hs13)⟩)
          have d2 := recLiftQ (rec_lebLen_det (spec := spec) (M := M) (oL + 8) hbLeb fp hp u m1 q0 isB xs hw (lt_trans hu32 (by norm_num)))
            (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
              c.data.mem (hp + 11) = spkU ∧ c.data.regs xA = u)
            (Post := fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
              c.data.mem = c0.data.mem ∧ c.data.mem (hp + 11) = spkU ∧ c.data.regs u3 = lebLen u)
            (fun _ ⟨hR, _, _, hxA⟩ => ⟨hR, hxA⟩)
            (fun _ _ ⟨_, hm, hs11, _⟩ ⟨hR', hm', hu3', _⟩ =>
              ⟨hR', hm'.trans hm, (congrFun hm' _).trans hs11, hu3'⟩)
          have d3 : ∃ g, DetB (spec := spec) w M p (oL + 18) 2
              (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
                c.data.mem (hp + 11) = spkU ∧ c.data.regs u3 = lebLen u) g (fun _ c => M1 c) 2 :=
            ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oL + 18) hbIncF).mono'
              (fun _ ⟨_, _, _, hu3⟩ => by det_simp [hu3]; exact ⟨fits_64 hw (by decide), fits_64 hw (by omega)⟩)
              (fun _ _ ⟨hR, hm, hs11, hu3⟩ _ => ⟨recOutSt_regOnly hR (by rfl), hm, hs11, by det_simp [ho, opkWireLen, hu3]; omega⟩) le_rfl⟩
          exact detSeqEx (detSeqEx d1 d2 rfl rfl le_rfl) d3 rfl rfl (by omega))
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
        (by simp [armOpk]) (by simp [armOpk]) (by omega)
  have dLd11 := detLiftEx (recLdScr_det (spec := spec) (M := M) (oL + 22) 11 xA hbLd11 fp hp m1 q0 isB xs hw (by decide) (by decide) (by decide) hfh15)
    (Pre' := M1) (Post := M2) (fun _ h => h.1)
    (fun _ _ ⟨_, hm, hs11, hxF⟩ ⟨hR', hm', hxA', hK'⟩ =>
      ⟨hR', hm'.trans hm, hxA'.trans hs11, (hK' xF (by decide) (by decide)).trans hxF⟩)
  have dI32 := recLiftQ (rec_i32FldLen_det (spec := spec) (M := M) (oL + 25) hbI32 fp hp spkU m1 q0 isB xs hw hspk)
    (Pre' := M2) (Post := M3) (fun _ ⟨hR, _, hxA, _⟩ => ⟨hR, hxA⟩)
    (fun _ _ ⟨_, hm, _, hxF⟩ ⟨hR', hm', hu3', hK'⟩ =>
      ⟨hR', hm'.trans hm, (hK' xF (by decide) (by decide)).trans hxF, hu3'⟩)
  have dAdd : ∃ g, DetB (spec := spec) w M p (oL + 52) 1 M3 g
      (fun _ c' => RecOutSt w fp hp m1 q0 isB xs c' ∧ c'.data.mem = c0.data.mem ∧
        c'.data.regs u3 = opkWireLen opkOpt + i32FldLen spkU) 1 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oL + 52) hbAdd).mono'
      (fun _ ⟨_, _, hxF, hu3⟩ => by det_simp [hxF, hu3]; exact fits_64 hw (by omega))
      (fun _ _ ⟨hR, hm, hxF, hu3⟩ _ => ⟨recOutSt_regOnly hR (by rfl), hm, by det_simp [hxF, hu3]⟩) le_rfl⟩
  exact detMonoEx (detSeqEx (detSeqEx (detSeqEx dOpk dLd11 rfl rfl le_rfl) dI32 rfl rfl le_rfl) dAdd rfl rfl (by omega))
    (fun _ ⟨⟨hR, hs11, hs12, hs13⟩, hc0⟩ => by subst hc0; exact ⟨hR, rfl, hs11, hs12, hs13⟩)
    (fun _ _ _ h => h) le_rfl

/-- `pendPreArm` spec (`180` instrs, `620` steps) when `pendingPreKey = true`
(`mode = if isB then 1 else 2`). -/
private theorem pendPreArm_det (oP : Nat) (hb : BlockAt p oP (pendPreArm oP))
    (fp hp spkU : Nat) (opkOpt : Option Nat) (m1 : Nat → Nat) (q0 : Nat) (isB : Bool)
    (xs : List (BitVec 8)) (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hspk : spkU < 2 ^ 32) (hopk : ∀ u, opkOpt = some u → u < 2 ^ 32) :
    let mode := if isB then 1 else 2
    let opkB : List (BitVec 8) := if isB then [] else opkWireOut opkOpt
    let spkB : List (BitVec 8) := if isB then [] else i32Fld 0x18#8 spkU
    let outPre := [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB
    ∃ g, DetB (spec := spec) w M p oP 180
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 8) = mode ∧
        c.data.mem (hp + 11) = spkU ∧
        c.data.mem (hp + 12) = (if opkOpt.isSome then 1 else 0) ∧
        c.data.mem (hp + 13) = opkOpt.getD 0)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ outPre) c' ∧ KeepScr1 hp c c')
      620 := by
  let mode := if isB then 1 else 2
  let opkB : List (BitVec 8) := if isB then [] else opkWireOut opkOpt
  let spkB : List (BitVec 8) := if isB then [] else i32Fld 0x18#8 spkU
  let midChk := ldScr 8 u1 ++ ldScr 12 u2 ++ [.const u4 1, .bin .sub u1 u1 u4, .bin .mul u2 u1 u2, .const u4 0]
  let armEmitOpk := ldScr 13 xA ++ emitCTagVar 0x08#8 (oP + 126)
  have hfh15 : Fits w (hp + 15) := fits_mono hfh (by omega)
  obtain ⟨hbLen, hbs1⟩ := blkSplit (oB := oP + 60)
    (by unfold pendPreArm at hb; simpa only [midChk, armEmitOpk, List.append_assoc] using hb :
      BlockAt p oP (((ldScr 8 u2 ++ [.const u4 2]) ++ iteCode (.eq u2 u4) [.const u3 0] (pendLenAlice (oP + 7)) (oP + 4)) ++
        (emitCTagDynLen 0x4a#8 35 (oP + 60) ++ (midChk ++ iteCode (.eq u2 u4) armEmitOpk [] (oP + 122))))) (by simp)
  obtain ⟨hbDyn, hbs2⟩ := blkSplit (oB := oP + 112) hbs1 (by simp)
  obtain ⟨hbMid, hbI2⟩ := blkSplit (oB := oP + 122) hbs2 (by simp [midChk])
  have hopkB_le : opkB.length ≤ 6 := by
    dsimp only [opkB]; cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, opkWireOut_length]
      cases ho : opkOpt with | none => simp [opkWireLen] | some u => simp only [opkWireLen]; have := lebLen_u32 (hopk u ho); omega
    · simp
  have hspkB_le : spkB.length ≤ 11 := by
    dsimp only [spkB]; cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, i32Fld_length]; exact i32FldLen_le_11 hspk
    · simp
  refine recParam0 fun c0 => ?_
  let P0 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepScr1 hp c0 c ∧
    c.data.mem (hp + 8) = mode ∧ c.data.mem (hp + 11) = spkU ∧
    c.data.mem (hp + 12) = (if opkOpt.isSome then 1 else 0) ∧ c.data.mem (hp + 13) = opkOpt.getD 0
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepScr1 hp c0 c ∧
    c.data.mem (hp + 8) = mode ∧ c.data.mem (hp + 12) = (if opkOpt.isSome then 1 else 0) ∧
    c.data.mem (hp + 13) = opkOpt.getD 0 ∧ c.data.regs u3 = opkB.length + spkB.length
  let xs1 := xs ++ [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)]
  let M2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs1 c ∧ KeepScr1 hp c0 c ∧
    c.data.mem (hp + 8) = mode ∧ c.data.mem (hp + 12) = (if opkOpt.isSome then 1 else 0) ∧
    c.data.mem (hp + 13) = opkOpt.getD 0
  let flagOpk : Nat := (mode - 1) * (if opkOpt.isSome then 1 else 0)
  let M3 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs1 c ∧ KeepScr1 hp c0 c ∧
    c.data.mem (hp + 13) = opkOpt.getD 0 ∧ c.data.regs u2 = flagOpk ∧ c.data.regs u4 = 0
  have dLen : ∃ g, DetB (spec := spec) w M p oP 60 P0 g (fun _ c => M1 c) 195 := by
    have hP0K : ∀ c c', P0 c → RecOutSt w fp hp m1 q0 isB xs c' → c'.data.mem = c.data.mem →
        (∀ i : Fin numRegs, i ≠ u2 → i ≠ u4 → i ≠ u5 → c'.data.regs i = c.data.regs i) → P0 c' :=
      fun _ _ ⟨_, hscr, hs8, hs11, hs12, hs13⟩ hR' hm' _ =>
        ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), (congrFun hm' _).trans hs8,
         (congrFun hm' _).trans hs11, (congrFun hm' _).trans hs12, (congrFun hm' _).trans hs13⟩
    cases hB : isB with
    | true =>
      exact recScrIteF (val := 1) (tE := 1) hbLen hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide)
        (by decide) hfh15 (by decide) (fun _ ⟨hR, _, hs8, _, _, _⟩ => ⟨hR, by simpa [mode, hB] using hs8⟩) hP0K
        (fun hbE => detLiftEx (recConst_det (spec := spec) (M := M) (oP + 5) u3 0 hbE fp hp m1 q0 isB xs (fits_64 hw (by decide)) (by decide))
          (fun _ h => h.1) (fun _ _ ⟨_, hscr, hs8, _, hs12, hs13⟩ ⟨hR', hm', hu3', _⟩ =>
            ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), (congrFun hm' _).trans hs8,
             (congrFun hm' _).trans hs12, (congrFun hm' _).trans hs13, by simpa [opkB, spkB, hB] using hu3'⟩))
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) rfl (by simp) (by omega)
    | false =>
      exact recScrIteT (tT := 185) hbLen hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide)
        (by decide) hfh15 (fun _ ⟨hR, _, hs8, _, _, _⟩ => ⟨hR, by simpa [mode, hB] using hs8⟩) hP0K
        (fun hbT => recLiftQ (pendLenAlice_det (spec := spec) (M := M) (oP + 7) hbT fp hp spkU opkOpt m1 q0 isB xs hw hfh hspk hopk)
          (fun _ ⟨hR, _, _, hs11, hs12, hs13⟩ => ⟨hR, hs11, hs12, hs13⟩)
          (fun _ _ ⟨_, hscr, hs8, _, hs12, hs13⟩ ⟨hR', hm', hu3'⟩ =>
            ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), (congrFun hm' _).trans hs8,
             (congrFun hm' _).trans hs12, (congrFun hm' _).trans hs13,
             by simpa [opkB, spkB, hB, opkWireOut_length, i32Fld_length] using hu3'⟩))
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) rfl (by simp) (by simp) (by omega)
  have dDyn := recLiftQ (emitCTagDynLen_det (spec := spec) (M := M) 0x4a#8 35 (oP + 60) hbDyn
      fp hp (opkB.length + spkB.length) m1 q0 isB xs hw (by omega) hfh)
    (Pre' := M1) (Post := M2) (fun _ ⟨hR, _, _, _, _, hu3⟩ => ⟨hR, hu3⟩)
    (fun _ _ ⟨_, hscr, hs8, hs12, hs13, _⟩ ⟨hR', hscr', _⟩ =>
      ⟨by simpa only [xs1, Nat.add_assoc] using hR', keepScr1_trans hscr hscr',
       (hscr' 8 (by decide) (by decide)).trans hs8, (hscr' 12 (by decide) (by decide)).trans hs12,
       (hscr' 13 (by decide) (by decide)).trans hs13⟩)
  have dMid : ∃ g, DetB (spec := spec) w M p (oP + 112) 10 M2 g (fun _ c => M3 c) 10 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oP + 112) hbMid).mono'
      (fun _ ⟨hR, _, hs8, hs12, _⟩ => by
        have hm_le : mode ≤ 2 := by dsimp only [mode]; split <;> omega
        have hs12_le : (if opkOpt.isSome then 1 else 0) ≤ 1 := by split <;> omega
        have hmul_le : (mode - 1) * (if opkOpt.isSome then 1 else 0) ≤ 1 := by
          dsimp only [mode]; cases isB <;> (split <;> omega)
        det_simp [midChk, ldScr, hR.1.2.2.1, hs8, hs12]
        exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), fits_mono hfh (by omega),
          fits_64 hw (by decide), fits_64 hw (by omega), fits_64 hw (by omega), fits_64 hw (by decide)⟩)
      (fun _ _ ⟨hR, hscr, hs8, hs12, hs13⟩ _ =>
        ⟨recOutSt_regOnly hR (by rfl), hscr, hs13, by det_simp [midChk, ldScr, hR.1.2.2.1, hs8, hs12, flagOpk], rfl⟩) le_rfl⟩
  have dOpkEmit : ∃ g, DetB (spec := spec) w M p (oP + 122) 58 M3 g
      (fun _ c' => RecOutSt w fp hp m1 q0 isB (xs1 ++ opkB) c' ∧ KeepScr1 hp c0 c') 310 := by
    by_cases hA_some : !isB && opkOpt.isSome
    · have hB : isB = false := by cases isB <;> simp at hA_some ⊢
      obtain ⟨u, ho⟩ : ∃ u, opkOpt = some u := by cases opkOpt <;> simp at hA_some ⊢
      have hu32 := hopk u ho; have hleb5 := lebLen_u32 hu32
      exact recIteF (PreE := M3) (tE := 300) hbI2
        (fun _ _ ⟨_, _, _, hu2, hu4⟩ => by simp [condHolds, hu2, hu4, flagOpk, mode, hB, ho])
        (fun hbE => by
          obtain ⟨hbL13, hbTV⟩ := blkSplit (oB := oP + 126) (by simpa only [armEmitOpk] using hbE) (by simp)
          have d1 := detLiftEx (recLdScr_det (spec := spec) (M := M) (oP + 123) 13 xA hbL13 fp hp m1 q0 isB xs1 hw (by decide) (by decide) (by decide) hfh15)
            (Pre' := M3) (Post := fun c => RecOutSt w fp hp m1 q0 isB xs1 c ∧ KeepScr1 hp c0 c ∧ c.data.regs xA = u)
            (fun _ h => h.1) (fun _ _ ⟨_, hscr, hs13, _, _⟩ ⟨hR', hm', hxA', _⟩ =>
              ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), hxA'.trans (by simpa [ho] using hs13)⟩)
          have d2 := recLiftQ (emitCTagVar_det (spec := spec) (M := M) 0x08#8 (oP + 126) hbTV fp hp u m1 q0 isB xs1 hw (lt_trans hu32 (by norm_num)) hfh)
            (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xs1 c ∧ KeepScr1 hp c0 c ∧ c.data.regs xA = u)
            (Post := fun c' => RecOutSt w fp hp m1 q0 isB (xs1 ++ opkB) c' ∧ KeepScr1 hp c0 c')
            (fun _ ⟨hR, _, hxA⟩ => ⟨hR, hxA⟩) (fun _ _ ⟨_, hscr, _⟩ ⟨hR', hscr', _⟩ =>
              ⟨by simpa [opkB, opkWireOut, hB, ho] using hR', keepScr1_trans hscr hscr'⟩)
          exact detSeqEx d1 d2 rfl rfl (by omega))
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
        (by simp [armEmitOpk]) (by simp [armEmitOpk]) (by omega)
    · have hflag0 : flagOpk = 0 := by dsimp only [flagOpk, mode]; cases hB : isB <;> cases ho : opkOpt <;> simp [hB, ho] at hA_some ⊢
      have hopkB_nil : opkB = [] := by dsimp only [opkB]; cases hB : isB <;> cases ho : opkOpt <;> simp [hB, ho, opkWireOut] at hA_some ⊢
      exact recIteT (PreT := M3) (ot := oP + 180) (lt := 0) (tT := 0) hbI2
        (fun _ _ ⟨_, _, _, hu2, hu4⟩ => by simp [condHolds, hu2, hu4, hflag0])
        (fun hbT => recNil hbT fun _ ⟨hR, hscr, _⟩ => ⟨by simpa [hopkB_nil] using hR, hscr⟩)
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (by simp [armEmitOpk]) rfl (by simp [armEmitOpk]) (by omega)
  exact detMonoEx (detSeqEx (detSeqEx (detSeqEx dLen dDyn rfl rfl le_rfl) dMid rfl rfl le_rfl) dOpkEmit rfl rfl (by omega))
    (fun _ ⟨⟨hR, hs8, hs11, hs12, hs13⟩, hc0⟩ => by subst hc0; exact ⟨hR, keepScr1_refl hp _, hs8, hs11, hs12, hs13⟩)
    (fun _ _ _ ⟨hR, hscr⟩ => ⟨by simpa only [xs1, List.append_assoc] using hR, hscr⟩) le_rfl

/-- Conditional padded 32-byte `ek` emitter (`[.const u4 0] ++ iteCode (.eq u3 u4) ...`) inside
`b4EkLoopBody` (`73` instrs, `2035` steps). -/
private theorem b4EkPadIte_det (oE : Nat)
    (hb : BlockAt p (oE + 313)
      ([.const u4 0] ++ iteCode (.eq u3 u4) (ldScr 4 u1 ++ emitCPad 4 8 (oE + 318)) [] (oE + 314)))
    (fp hp hb0 pEk : Nat) (ek : List (BitVec 8)) (doEmit : Bool)
    (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hblob : BlobAt w m1 hb0 hp pEk (BitCodec.encode ek))
    (hf_ek : Fits w (9 * ek.length + 1)) :
    let ekOut := if doEmit then ek.take 32 ++ List.replicate (32 - ek.length) 0#8 else []
    ∃ g, DetB (spec := spec) w M p (oE + 313) 73
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 4) = pEk ∧ c.data.regs u3 = doEmit.toNat)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ ekOut) c' ∧ KeepScr1 hp c c')
      2035 := by
  let armPad := ldScr 4 u1 ++ emitCPad 4 8 (oE + 318)
  have hfh15 : Fits w (hp + 15) := fits_mono hfh (by omega)
  obtain ⟨hbZ, hbI⟩ := blkSplit (oB := oE + 314) hb (by simp)
  refine recParam0 fun c0 => ?_
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepScr1 hp c0 c ∧
    c.data.mem (hp + 4) = pEk ∧ c.data.regs u3 = doEmit.toNat ∧ c.data.regs u4 = 0
  have dZ := detLiftEx (recConst_det (spec := spec) (M := M) (oE + 313) u4 0 hbZ fp hp m1 q0 isB xs (fits_64 hw (by decide)) (by decide))
    (Pre' := fun c => (RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem (hp + 4) = pEk ∧ c.data.regs u3 = doEmit.toNat) ∧ c = c0)
    (Post := M1) (fun _ h => h.1.1) (fun _ _ ⟨⟨_, hs4, hu3⟩, hc0⟩ ⟨hR', hm', hu4', hK'⟩ => by
      subst hc0; exact ⟨hR', keepScr1_of_mem_eq hm', (congrFun hm' _).trans hs4, (hK' u3 (by decide)).trans hu3, hu4'⟩)
  have dI : ∃ g, DetB (spec := spec) w M p (oE + 314) 72 M1 g
      (fun _ c' => RecOutSt w fp hp m1 q0 isB (xs ++ (if doEmit then ek.take 32 ++ List.replicate (32 - ek.length) 0#8 else [])) c' ∧ KeepScr1 hp c0 c') 2034 := by
    cases doEmit with
    | false =>
      exact recIteT (PreT := M1) (ot := oE + 386) (lt := 0) (tT := 0) hbI
        (fun _ _ ⟨_, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4])
        (fun hbT => recNil hbT fun _ ⟨hR, hscr, _⟩ => ⟨by simpa using hR, hscr⟩)
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (by simp [armPad]) rfl (by simp [armPad]) (by omega)
    | true =>
      exact recIteF (PreE := M1) (tE := 2030) hbI
        (fun _ _ ⟨_, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4])
        (fun hbE => by
          obtain ⟨hbL4, hbP⟩ := blkSplit (oB := oE + 318) (by simpa only [armPad] using hbE) (by simp)
          have d1 := detLiftEx (recLdScr_det (spec := spec) (M := M) (oE + 315) 4 u1 hbL4 fp hp m1 q0 isB xs hw (by decide) (by decide) (by decide) hfh15)
            (Pre' := M1) (Post := fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ KeepScr1 hp c0 c ∧ c.data.regs u1 = pEk)
            (fun _ h => h.1) (fun _ _ ⟨_, hscr, hs4, _, _⟩ ⟨hR', hm', hu1', _⟩ =>
              ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), hu1'.trans hs4⟩)
          have d2 := recLiftQ (emitCPad_det (spec := spec) (M := M) 4 8 (oE + 318) hbP fp hp hb0 pEk ek m1 q0 isB xs hw (by decide) (by decide) (by decide) hblob hf_ek hfh)
            (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ KeepScr1 hp c0 c ∧ c.data.regs u1 = pEk)
            (Post := fun c' => RecOutSt w fp hp m1 q0 isB (xs ++ (ek.take 32 ++ List.replicate (32 - ek.length) 0#8)) c' ∧ KeepScr1 hp c0 c')
            (fun _ ⟨hR, _, hu1⟩ => ⟨hR, hu1⟩) (fun _ _ ⟨_, hscr, _⟩ ⟨hR', hscr'⟩ => ⟨by simpa using hR', keepScr1_trans hscr hscr'⟩)
          exact detSeqEx d1 d2 rfl rfl (by omega))
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
        (by simp [armPad]) (by simp [armPad]) (by omega)
  exact detSeqEx dZ dI rfl rfl (by omega)

/-- `b4EkLoop` spec (`597` instrs, `6500` steps): emits Fields 9, 10, 11, 13 using `KeepNo3 hp`
(preserving `s2 = S_pq` and all `s4..s15`). -/
private theorem b4EkLoop_det (oL : Nat) (hb : BlockAt p oL (b4EkLoop oL))
    (fp hp hb0 pEk remReg locReg spkU : Nat) (opkOpt : Option Nat) (ek : List (BitVec 8))
    (m1 : Nat → Nat) (q0 : Nat) (isB pend : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hremR : remReg < 2 ^ 32) (hlocR : locReg < 2 ^ 32) (hspk : spkU < 2 ^ 32)
    (hopk : ∀ u, opkOpt = some u → u < 2 ^ 32)
    (hblob_ek : BlobAt w m1 hb0 hp pEk (BitCodec.encode ek))
    (hf_ek : Fits w (9 * ek.length + 1)) :
    let mode := if !pend then 0 else if isB then 1 else 2
    let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
    let outEk := pendWireOut isB pend spkU opkOpt ek32 ++
      u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg ++ ([0x6a#8, 0x21#8, 0x05#8] ++ ek32)
    ∃ g, DetB (spec := spec) w M p oL 597
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 4) = pEk ∧
        c.data.mem (hp + 8) = mode ∧ c.data.mem (hp + 9) = remReg ∧
        c.data.mem (hp + 10) = locReg ∧ c.data.mem (hp + 11) = spkU ∧
        c.data.mem (hp + 12) = (if opkOpt.isSome then 1 else 0) ∧
        c.data.mem (hp + 13) = opkOpt.getD 0 ∧
        c.data.regs u1 = 0 ∧ c.data.regs u4 = 2)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ outEk) c' ∧ KeepNo3 hp c c')
      6500 := by
  obtain ⟨hbrL, hbB_raw, hjL⟩ := loop_parts 595 hb
  let oE := oL + 1
  have hfh15 : Fits w (hp + 15) := fits_mono hfh (by omega)
  let mode := if !pend then 0 else if isB then 1 else 2
  let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
  let topE := emitCPack [0x6a#8, 0x21#8, 0x05#8] (oE + 5) ++ [.const u3 1]
  let inPendE := pendPreArm (oE + 71) ++ (emitCPack [0x12#8, 0x21#8, 0x05#8] (oE + 251) ++ [.const u3 1])
  let topT := (ldScr 8 u2 ++ [.const u4 0]) ++ iteCode (.eq u2 u4) inPendE [.const u3 0] (oE + 70)
  let padBlk := [.const u4 0] ++ iteCode (.eq u3 u4) (ldScr 4 u1 ++ emitCPad 4 8 (oE + 318)) [] (oE + 314)
  let spkArm := ldScr 11 xA ++ emitCI32C 0x18#8 (oE + 401)
  let botT := ((ldScr 8 u2 ++ [.const u4 2]) ++ iteCode (.eq u2 u4) [] spkArm (oE + 396)) ++
    (emitScrU32FldCode 9 0x50#8 (oE + 468) ++ emitScrU32FldCode 10 0x58#8 (oE + 527))
  let incTail := ldScr 3 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 3 u1 ++ [.const u4 2]
  obtain ⟨hbTop, hbs1⟩ := blkSplit (oB := oE + 313)
    (by have hB : BlockAt p oE (b4EkLoopBody oE) := hbB_raw
        unfold b4EkLoopBody at hB
        simpa only [topE, inPendE, topT, padBlk, spkArm, botT, incTail, List.append_assoc] using hB :
      BlockAt p oE (((ldScr 3 u1 ++ [.const u4 0]) ++ iteCode (.eq u1 u4) topE topT (oE + 4)) ++
        (padBlk ++ (((ldScr 3 u1 ++ [.const u4 0]) ++ iteCode (.eq u1 u4) [] botT (oE + 390)) ++ incTail))))
    (by simp [topE, topT, inPendE])
  obtain ⟨hbPad, hbs2⟩ := blkSplit (oB := oE + 386) hbs1 (by simp [padBlk])
  obtain ⟨hbBot, hbInc⟩ := blkSplit (oB := oE + 586) hbs2 (by simp [botT, spkArm])
  let xsIter0 := xs ++ pendWireOut isB pend spkU opkOpt ek32 ++ u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg
  let xsIter1 := xsIter0 ++ ([0x6a#8, 0x21#8, 0x05#8] ++ ek32)
  let prePendBytes : List (BitVec 8) :=
    if pend then
      let opkB := if isB then [] else opkWireOut opkOpt
      let spkB := if isB then [] else i32Fld 0x18#8 spkU
      [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB ++ [0x12#8, 0x21#8, 0x05#8]
    else []
  let xsMid0 := (xs ++ prePendBytes) ++ (if pend then ek32 else [])
  let spkOptOut : List (BitVec 8) := if pend && !isB then i32Fld 0x18#8 spkU else []
  have hxs0_eq : xsMid0 ++ spkOptOut ++ u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg = xsIter0 := by
    dsimp only [xsMid0, xsIter0, prePendBytes, spkOptOut, pendWireOut, ek32]; cases pend <;> cases isB <;> simp [List.append_assoc]
  refine recParam0 fun c0 => ?_
  let S0 (c : RAMCfg numRegs) : Prop := KeepNo3 hp c0 c ∧ c.data.mem (hp + 3) = 0 ∧
    c.data.mem (hp + 4) = pEk ∧ c.data.mem (hp + 8) = mode ∧ c.data.mem (hp + 9) = remReg ∧
    c.data.mem (hp + 10) = locReg ∧ c.data.mem (hp + 11) = spkU ∧
    c.data.mem (hp + 12) = (if opkOpt.isSome then 1 else 0) ∧ c.data.mem (hp + 13) = opkOpt.getD 0
  let R0 (c : RAMCfg numRegs) : Prop := S0 c ∧ c.data.regs u1 = 0 ∧ c.data.regs u4 = 2
  let R1 (c : RAMCfg numRegs) : Prop := KeepNo3 hp c0 c ∧ c.data.mem (hp + 3) = 1 ∧ c.data.mem (hp + 4) = pEk ∧
    c.data.regs u1 = 1 ∧ c.data.regs u4 = 2
  let R2 (c : RAMCfg numRegs) : Prop := KeepNo3 hp c0 c ∧ c.data.regs u1 = 2 ∧ c.data.regs u4 = 2
  -- Helper lifting `KeepScr1` across `S0`
  have hS0Keep : ∀ {c c' : RAMCfg numRegs}, S0 c → KeepScr1 hp c c' → S0 c' :=
    fun ⟨hK, hs3, hs4, hs8, hs9, hs10, hs11, hs12, hs13⟩ hscr =>
      ⟨hK.trans (KeepNo3.of_keepScr1 hscr), (hscr 3 (by decide) (by decide)).trans hs3,
       (hscr 4 (by decide) (by decide)).trans hs4, (hscr 8 (by decide) (by decide)).trans hs8,
       (hscr 9 (by decide) (by decide)).trans hs9, (hscr 10 (by decide) (by decide)).trans hs10,
       (hscr 11 (by decide) (by decide)).trans hs11, (hscr 12 (by decide) (by decide)).trans hs12,
       (hscr 13 (by decide) (by decide)).trans hs13⟩
  -- Step 0 (`s3 = 0`)
  have dTop0 : ∃ g, DetB (spec := spec) w M p oE 313
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ S0 c) g
      (fun _ c => RecOutSt w fp hp m1 q0 isB (xs ++ prePendBytes) c ∧ S0 c ∧ c.data.regs u3 = pend.toNat) 810 :=
    recScrIteT (tT := 804) hbTop hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15
      (fun _ ⟨hR, hS⟩ => ⟨hR, hS.2.1⟩) (fun _ _ ⟨_, hS⟩ hR' hm' _ => ⟨hR', hS0Keep hS (keepScr1_of_mem_eq hm')⟩)
      (fun hbTT => by
        cases hpnd : pend with
        | false =>
          exact recScrIteT (L := 247) (tT := 1) (tB := 804) hbTT hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15
            (fun _ ⟨hR, hS⟩ => ⟨hR, by simpa [mode, hpnd] using hS.2.2.2.1⟩)
            (fun _ _ ⟨_, hS⟩ hR' hm' _ => ⟨hR', hS0Keep hS (keepScr1_of_mem_eq hm')⟩)
            (fun hbC => detLiftEx (recConst_det (spec := spec) (M := M) (oE + 312) u3 0 hbC fp hp m1 q0 isB xs (fits_64 hw (by decide)) (by decide))
              (fun _ h => h.1) (fun _ _ ⟨_, hS⟩ ⟨hR', hm', hu3', _⟩ => ⟨by simpa [prePendBytes, hpnd] using hR', hS0Keep hS (keepScr1_of_mem_eq hm'), hu3'⟩))
            (fun _ _ ⟨hR, hS⟩ => ⟨recOutSt_goto _ hR, hS⟩) (by simp [inPendE]) rfl (by simp [inPendE]) (by omega)
        | true =>
          have hmne : (if isB then 1 else 2) ≠ 0 := by cases isB <;> decide
          exact recScrIteF (L := 247) (le := 240) (val := if isB then 1 else 2) (tE := 780) (tB := 804) hbTT hw (by decide) (fits_64 hw (by decide))
            (by decide) (by decide) (by decide) hfh15 hmne
            (fun _ ⟨hR, hS⟩ => ⟨hR, by simpa [mode, hpnd] using hS.2.2.2.1⟩)
            (fun _ _ ⟨_, hS⟩ hR' hm' _ => ⟨hR', hS0Keep hS (keepScr1_of_mem_eq hm')⟩)
            (fun hbPE => by
              obtain ⟨hbPA, hbP12⟩ := blkSplit (oB := oE + 251) (by simpa only [inPendE] using hbPE) (by simp)
              let opkB : List (BitVec 8) := if isB then [] else opkWireOut opkOpt
              let spkB : List (BitVec 8) := if isB then [] else i32Fld 0x18#8 spkU
              let outPA := [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB
              have d1 := recLiftQ (pendPreArm_det (spec := spec) (M := M) (oE + 71) hbPA fp hp spkU opkOpt m1 q0 isB xs hw hfh hspk hopk)
                (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ S0 c)
                (Post := fun c => RecOutSt w fp hp m1 q0 isB (xs ++ outPA) c ∧ S0 c)
                (fun _ ⟨hR, hS⟩ => ⟨hR, by simpa [mode, hpnd] using hS.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2⟩)
                (fun _ _ ⟨_, hS⟩ ⟨hR', hscr'⟩ => ⟨hR', hS0Keep hS hscr'⟩)
              have d2 := recLiftQ (emitPackSetU3_det (spec := spec) (M := M) [0x12#8, 0x21#8, 0x05#8] (oE + 251) hbP12 fp hp m1 q0 isB (xs ++ outPA) hw (by decide) hfh)
                (Pre' := fun c => RecOutSt w fp hp m1 q0 isB (xs ++ outPA) c ∧ S0 c)
                (Post := fun c => RecOutSt w fp hp m1 q0 isB (xs ++ prePendBytes) c ∧ S0 c ∧ c.data.regs u3 = true.toNat)
                (fun _ h => h.1) (fun _ _ ⟨_, hS⟩ ⟨hR', hscr', _, hu3'⟩ =>
                  ⟨by simpa only [prePendBytes, hpnd, outPA, opkB, spkB, List.append_assoc, ↓reduceIte] using hR', hS0Keep hS hscr', hu3'⟩)
              exact detSeqEx d1 d2 rfl (by simp) (by simp [loadPackBytes]))
            (fun _ _ ⟨hR, hS⟩ => ⟨recOutSt_goto _ hR, hS⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
            (by simp [inPendE]) (by simp [inPendE]) (by omega))
      (fun _ _ ⟨hR, hS⟩ => ⟨recOutSt_goto _ hR, hS⟩) (by simp [topE]) (by simp [topT, inPendE]) (by simp [topE, topT, inPendE]) (by omega)
  have dPad0 := recLiftQ (b4EkPadIte_det (spec := spec) (M := M) oE hbPad fp hp hb0 pEk ek pend m1 q0 isB (xs ++ prePendBytes) hw hfh hblob_ek hf_ek)
    (Pre' := fun c => RecOutSt w fp hp m1 q0 isB (xs ++ prePendBytes) c ∧ S0 c ∧ c.data.regs u3 = pend.toNat)
    (Post := fun c => RecOutSt w fp hp m1 q0 isB xsMid0 c ∧ S0 c)
    (fun _ ⟨hR, hS, hu3⟩ => ⟨hR, hS.2.2.1, hu3⟩) (fun _ _ ⟨_, hS, _⟩ ⟨hR', hscr'⟩ => ⟨hR', hS0Keep hS hscr'⟩)
  have dBot0 : ∃ g, DetB (spec := spec) w M p (oE + 386) 200
      (fun c => RecOutSt w fp hp m1 q0 isB xsMid0 c ∧ S0 c) g
      (fun _ c => RecOutSt w fp hp m1 q0 isB xsIter0 c ∧ S0 c) 1200 :=
    recScrIteT (tT := 1190) hbBot hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15
      (fun _ ⟨hR, hS⟩ => ⟨hR, hS.2.1⟩) (fun _ _ ⟨_, hS⟩ hR' hm' _ => ⟨hR', hS0Keep hS (keepScr1_of_mem_eq hm')⟩)
      (fun hbBT => by
        obtain ⟨hbSpk, hb5058⟩ := blkSplit (oB := oE + 468) (by simpa only [botT] using hbBT) (by simp [spkArm])
        obtain ⟨hb50, hb58⟩ := blkSplit (oB := oE + 527) hb5058 (by simp)
        have dSpk : ∃ g, DetB (spec := spec) w M p (oE + 392) 76
            (fun c => RecOutSt w fp hp m1 q0 isB xsMid0 c ∧ S0 c) g
            (fun _ c => RecOutSt w fp hp m1 q0 isB (xsMid0 ++ spkOptOut) c ∧ S0 c) 569 := by
          by_cases hM2 : pend && !isB
          · have hm2 : mode = 2 := by dsimp only [mode]; cases pend <;> cases isB <;> simp at hM2 ⊢
            exact recScrIteT (tT := 560) hbSpk hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15
              (fun _ ⟨hR, hS⟩ => ⟨hR, hS.2.2.2.1.trans hm2⟩) (fun _ _ ⟨_, hS⟩ hR' hm' _ => ⟨hR', hS0Keep hS (keepScr1_of_mem_eq hm')⟩)
              (fun hbST => by
                obtain ⟨hbL11, hbI18⟩ := blkSplit (oB := oE + 401) (by simpa only [spkArm] using hbST) (by simp)
                have d1 := detLiftEx (recLdScr_det (spec := spec) (M := M) (oE + 398) 11 xA hbL11 fp hp m1 q0 isB xsMid0 hw (by decide) (by decide) (by decide) hfh15)
                  (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xsMid0 c ∧ S0 c)
                  (Post := fun c => RecOutSt w fp hp m1 q0 isB xsMid0 c ∧ S0 c ∧ c.data.regs xA = spkU)
                  (fun _ h => h.1)
                  (fun _ _ ⟨_, hS⟩ ⟨hR', hm', hxA', _⟩ => ⟨hR', hS0Keep hS (keepScr1_of_mem_eq hm'), hxA'.trans hS.2.2.2.2.2.2.1⟩)
                have d2 := recLiftQ (emitCI32C_det (spec := spec) (M := M) 0x18#8 (oE + 401) hbI18 fp hp spkU m1 q0 isB xsMid0 hw hspk hfh)
                  (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xsMid0 c ∧ S0 c ∧ c.data.regs xA = spkU)
                  (Post := fun c => RecOutSt w fp hp m1 q0 isB (xsMid0 ++ spkOptOut) c ∧ S0 c)
                  (fun _ ⟨hR, _, hxA⟩ => ⟨hR, hxA⟩) (fun _ _ ⟨_, hS, _⟩ ⟨hR', hscr', _⟩ => ⟨by simpa [spkOptOut, hM2] using hR', hS0Keep hS hscr'⟩)
                exact detSeqEx d1 d2 rfl rfl (by omega))
              (fun _ _ ⟨hR, hS⟩ => ⟨recOutSt_goto _ hR, hS⟩) rfl (by simp [spkArm]) (by simp [spkArm]) (by omega)
          · have hmne : mode ≠ 2 := by dsimp only [mode]; cases pend <;> cases isB <;> simp at hM2 ⊢
            exact recScrIteF (val := mode) (tE := 0) hbSpk hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide)
              (by decide) hfh15 hmne (fun _ ⟨hR, hS⟩ => ⟨hR, hS.2.2.2.1⟩)
              (fun _ _ ⟨_, hS⟩ hR' hm' _ => ⟨hR', hS0Keep hS (keepScr1_of_mem_eq hm')⟩)
              (fun hbSE => recNil hbSE fun _ ⟨hR, hS⟩ => ⟨by simpa [spkOptOut, hM2] using hR, hS⟩)
              (fun _ _ ⟨hR, hS⟩ => ⟨recOutSt_goto _ hR, hS⟩) (fun _ _ ⟨hR, hS⟩ => ⟨recOutSt_goto _ hR, hS⟩) rfl (by simp [spkArm]) (by omega)
        have d50 := recLiftQ (emitScrU32Fld_det (spec := spec) (M := M) 9 0x50#8 (oE + 468) hb50 fp hp remReg m1 q0 isB (xsMid0 ++ spkOptOut) hw (by decide) hremR hfh)
          (Pre' := fun c => RecOutSt w fp hp m1 q0 isB (xsMid0 ++ spkOptOut) c ∧ S0 c)
          (Post := fun c => RecOutSt w fp hp m1 q0 isB ((xsMid0 ++ spkOptOut) ++ u32Fld 0x50#8 remReg) c ∧ S0 c)
          (fun _ ⟨hR, hS⟩ => ⟨hR, hS.2.2.2.2.1⟩) (fun _ _ ⟨_, hS⟩ ⟨hR', hscr', _⟩ => ⟨hR', hS0Keep hS hscr'⟩)
        have d58 := recLiftQ (emitScrU32Fld_det (spec := spec) (M := M) 10 0x58#8 (oE + 527) hb58 fp hp locReg m1 q0 isB ((xsMid0 ++ spkOptOut) ++ u32Fld 0x50#8 remReg) hw (by decide) hlocR hfh)
          (Pre' := fun c => RecOutSt w fp hp m1 q0 isB ((xsMid0 ++ spkOptOut) ++ u32Fld 0x50#8 remReg) c ∧ S0 c)
          (Post := fun c => RecOutSt w fp hp m1 q0 isB xsIter0 c ∧ S0 c)
          (fun _ ⟨hR, hS⟩ => ⟨hR, hS.2.2.2.2.2.1⟩) (fun _ _ ⟨_, hS⟩ ⟨hR', hscr', _⟩ => ⟨hxs0_eq ▸ hR', hS0Keep hS hscr'⟩)
        exact detSeqEx (detSeqEx dSpk d50 rfl rfl le_rfl) d58 rfl rfl (by omega))
      (fun _ _ ⟨hR, hS⟩ => ⟨recOutSt_goto _ hR, hS⟩) rfl (by simp [botT, spkArm]) (by simp [botT, spkArm]) (by omega)
  have dInc0 := detLiftEx (recIncScr3_det (spec := spec) (M := M) (oE + 586) 0 2 (by simpa only [incTail, List.append_assoc] using hbInc)
      fp hp m1 q0 isB xsIter0 hw (fits_64 hw (by decide)) (fits_64 hw (by decide)) hfh15)
    (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xsIter0 c ∧ S0 c)
    (Post := fun c => RecOutSt w fp hp m1 q0 isB xsIter0 c ∧ R1 c)
    (fun _ ⟨hR, hS⟩ => ⟨hR, hS.2.1⟩)
    (fun _ _ ⟨_, hS⟩ ⟨hR', hm', hu1', hu4', _⟩ =>
      ⟨hR', hS.1.trans (keepNo3_upd3 hm'), by rw [hm', Function.update_self],
       (keepNo3_upd3 hm' 4 (by decide) (by decide) (by decide)).trans hS.2.2.1, hu1', hu4'⟩)
  have dStep0 : ∃ g, DetB (spec := spec) w M p oE 595 (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧ R0 c) g
      (fun _ c => RecOutSt w fp hp m1 q0 isB xsIter0 c ∧ R1 c) 4250 :=
    detMonoEx (detSeqEx (detSeqEx (detSeqEx dTop0 dPad0 rfl rfl le_rfl) dBot0 rfl rfl le_rfl) dInc0 rfl rfl (by omega))
      (fun _ ⟨hR, hS, _⟩ => ⟨hR, hS⟩) (fun _ _ _ h => h) le_rfl
  -- Step 1 (`s3 = 1`)
  let S1 (c : RAMCfg numRegs) : Prop := KeepNo3 hp c0 c ∧ c.data.mem (hp + 3) = 1 ∧ c.data.mem (hp + 4) = pEk
  have hS1Keep : ∀ {c c' : RAMCfg numRegs}, S1 c → KeepScr1 hp c c' → S1 c' :=
    fun ⟨hK, hs3, hs4⟩ hscr => ⟨hK.trans (KeepNo3.of_keepScr1 hscr), (hscr 3 (by decide) (by decide)).trans hs3,
      (hscr 4 (by decide) (by decide)).trans hs4⟩
  have dTop1 : ∃ g, DetB (spec := spec) w M p oE 313 (fun c => RecOutSt w fp hp m1 q0 isB xsIter0 c ∧ S1 c) g
      (fun _ c => RecOutSt w fp hp m1 q0 isB (xsIter0 ++ [0x6a#8, 0x21#8, 0x05#8]) c ∧ S1 c ∧ c.data.regs u3 = true.toNat) 155 :=
    recScrIteF (val := 1) hbTop hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15 (by decide)
      (fun _ ⟨hR, hS⟩ => ⟨hR, hS.2.1⟩) (fun _ _ ⟨_, hS⟩ hR' hm' _ => ⟨hR', hS1Keep hS (keepScr1_of_mem_eq hm')⟩)
      (fun hbTE => recLiftQ (emitPackSetU3_det (spec := spec) (M := M) [0x6a#8, 0x21#8, 0x05#8] (oE + 5) hbTE fp hp m1 q0 isB xsIter0 hw (by decide) hfh)
        (fun _ h => h.1) (fun _ _ ⟨_, hS⟩ ⟨hR', hscr', _, hu3'⟩ => ⟨hR', hS1Keep hS hscr', hu3'⟩))
      (fun _ _ ⟨hR, hS⟩ => ⟨recOutSt_goto _ hR, hS⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
      (by simp [topE]) (by simp [topE, topT, inPendE]) (by simp [loadPackBytes])
  have dPad1 := recLiftQ (b4EkPadIte_det (spec := spec) (M := M) oE hbPad fp hp hb0 pEk ek true m1 q0 isB (xsIter0 ++ [0x6a#8, 0x21#8, 0x05#8]) hw hfh hblob_ek hf_ek)
    (Pre' := fun c => RecOutSt w fp hp m1 q0 isB (xsIter0 ++ [0x6a#8, 0x21#8, 0x05#8]) c ∧ S1 c ∧ c.data.regs u3 = true.toNat)
    (Post := fun c => RecOutSt w fp hp m1 q0 isB xsIter1 c ∧ S1 c)
    (fun _ ⟨hR, hS, hu3⟩ => ⟨hR, hS.2.2, hu3⟩)
    (fun _ _ ⟨_, hS, _⟩ ⟨hR', hscr'⟩ => ⟨by simpa only [xsIter1, ek32, List.append_assoc, ↓reduceIte] using hR', hS1Keep hS hscr'⟩)
  have dBot1 : ∃ g, DetB (spec := spec) w M p (oE + 386) 200 (fun c => RecOutSt w fp hp m1 q0 isB xsIter1 c ∧ S1 c) g
      (fun _ c => RecOutSt w fp hp m1 q0 isB xsIter1 c ∧ S1 c) 8 :=
    recScrIteF (val := 1) (tE := 0) hbBot hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15 (by decide)
      (fun _ ⟨hR, hS⟩ => ⟨hR, hS.2.1⟩) (fun _ _ ⟨_, hS⟩ hR' hm' _ => ⟨hR', hS1Keep hS (keepScr1_of_mem_eq hm')⟩)
      (fun hbBE => recNil hbBE fun _ h => h)
      (fun _ _ ⟨hR, hS⟩ => ⟨recOutSt_goto _ hR, hS⟩) (fun _ _ ⟨hR, hS⟩ => ⟨recOutSt_goto _ hR, hS⟩)
      rfl (by simp [botT, spkArm]) (by omega)
  have dInc1 := detLiftEx (recIncScr3_det (spec := spec) (M := M) (oE + 586) 1 2 (by simpa only [incTail, List.append_assoc] using hbInc)
      fp hp m1 q0 isB xsIter1 hw (fits_64 hw (by decide)) (fits_64 hw (by decide)) hfh15)
    (Pre' := fun c => RecOutSt w fp hp m1 q0 isB xsIter1 c ∧ S1 c)
    (Post := fun c => RecOutSt w fp hp m1 q0 isB xsIter1 c ∧ R2 c)
    (fun _ ⟨hR, hS⟩ => ⟨hR, hS.2.1⟩)
    (fun _ _ ⟨_, hS⟩ ⟨hR', hm', hu1', hu4', _⟩ => ⟨hR', hS.1.trans (keepNo3_upd3 hm'), hu1', hu4'⟩)
  have dStep1 : ∃ g, DetB (spec := spec) w M p oE 595 (fun c => RecOutSt w fp hp m1 q0 isB xsIter0 c ∧ R1 c) g
      (fun _ c => RecOutSt w fp hp m1 q0 isB xsIter1 c ∧ R2 c) 2210 :=
    detMonoEx (detSeqEx (detSeqEx (detSeqEx dTop1 dPad1 rfl rfl le_rfl) dBot1 rfl rfl le_rfl) dInc1 rfl rfl (by omega))
      (fun _ ⟨hR, hK, hs3, hs4, _⟩ => ⟨hR, hK, hs3, hs4⟩) (fun _ _ _ h => h) le_rfl
  -- Unroll the 2-step loop
  have dD2 := recLDone (spec := spec) (M := M) (w := w) (fp := fp) (hp := hp) (m1 := m1) (q0 := q0) (isB := isB) (xs := xsIter1) (R := R2) hbrL (fun _ _ ⟨_, _, hu1, hu4⟩ => by simp [condHolds, hu1, hu4])
  have dS12 := recLStep (R1 := R1) hbrL hjL (fun _ _ ⟨_, _, _, _, hu1, hu4⟩ => by simp [condHolds, hu1, hu4]) dStep1 dD2
  have dS01 := recLStep (R1 := R0) hbrL hjL (fun _ _ ⟨_, _, hu1, hu4⟩ => by simp [condHolds, hu1, hu4]) dStep0 dS12
  exact detMonoEx dS01
    (fun _ ⟨⟨hR, hs3, hs4, hs8, hs9, hs10, hs11, hs12, hs13, hu1, hu4⟩, hc0⟩ => by
      subst hc0; exact ⟨hR, ⟨KeepNo3.refl hp _, hs3, hs4, hs8, hs9, hs10, hs11, hs12, hs13⟩, hu1, hu4⟩)
    (fun _ _ _ ⟨hR, hK, _⟩ => ⟨by simpa only [xsIter1, xsIter0, List.append_assoc] using hR, hK⟩) (by omega)

/-- `b4Field14Code` spec (`292` instrs, `100500` steps): emits Field 14 (`kybWireOut`) with
`KeepScr1 hp`. -/
private theorem b4Field14_det (oK : Nat) (hb : BlockAt p oK (b4Field14Code oK))
    (fp hp hb0 pKem pqspkU : Nat) (kem : List (BitVec 8))
    (m1 : Nat → Nat) (q0 : Nat) (isB pend : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020)) (hpqspk : pqspkU < 2 ^ 32)
    (hblob_kem : BlobAt w m1 hb0 hp pKem (BitCodec.encode kem))
    (hf_kem : Fits w (9 * kem.length + 1)) :
    let mode := if !pend then 0 else if isB then 1 else 2
    let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
    ∃ g, DetB (spec := spec) w M p oK 292
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 5) = pKem ∧ c.data.mem (hp + 8) = mode ∧
        c.data.mem (hp + 14) = pqspkU)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ kybWireOut isB pend pqspkU kem1568) c' ∧
        KeepScr1 hp c c')
      100500 := by
  let mode := if !pend then 0 else if isB then 1 else 2
  let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
  have hfh15 : Fits w (hp + 15) := fits_mono hfh (by omega)
  have hb' : BlockAt p oK ((ldScr 8 u2 ++ [.const u4 2]) ++ iteCode (.eq u2 u4) [] (kybEmitArm (oK + 6)) (oK + 4)) := hb
  refine recParam0 fun c0 => ?_
  let P0 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepScr1 hp c0 c ∧
    c.data.mem (hp + 5) = pKem ∧ c.data.mem (hp + 8) = mode ∧ c.data.mem (hp + 14) = pqspkU
  have hP0K : ∀ c c', P0 c → RecOutSt w fp hp m1 q0 isB xs c' → c'.data.mem = c.data.mem →
      (∀ i : Fin numRegs, i ≠ u2 → i ≠ u4 → i ≠ u5 → c'.data.regs i = c.data.regs i) → P0 c' :=
    fun _ _ ⟨_, hscr, hs5, hs8, hs14⟩ hR' hm' _ =>
      ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), (congrFun hm' _).trans hs5,
       (congrFun hm' _).trans hs8, (congrFun hm' _).trans hs14⟩
  refine detMonoEx (Pre := P0) ?_
    (fun _ ⟨⟨hR, hs5, hs8, hs14⟩, hc0⟩ => by subst hc0; exact ⟨hR, keepScr1_refl hp _, hs5, hs8, hs14⟩)
    (fun _ _ _ h => h) le_rfl
  by_cases hKyb : pend && !isB
  · have hmode_eq : mode = 2 := by dsimp only [mode]; cases pend <;> cases isB <;> simp at hKyb ⊢
    exact recScrIteT (tT := 100400) hb' hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15
      (fun _ ⟨hR, _, _, hs8, _⟩ => ⟨hR, hs8.trans hmode_eq⟩) hP0K
      (fun hbArm => by
        let oA := oK + 6
        let calc1572 := constByte xA 98#8 ++ [.const u5 4, .bin .shiftLeft xA xA u5, .bin .add xA xA u5, .bin .add xA xA u3]
        obtain ⟨hbLd14, hba1⟩ := blkSplit (oB := oA + 3)
          (by unfold kybEmitArm at hbArm; simpa only [oA, calc1572, List.append_assoc, List.length_nil] using hbArm :
            BlockAt p oA (ldScr 14 xA ++ (u32FldLenCode (oA + 3) ++ (calc1572 ++ (emitCLenHdr 0x72#8 (oA + 28) ++
              (emitScrU32FldCode 14 0x08#8 (oA + 90) ++ (emitCPack [0x12#8, 0xa1#8, 0x0c#8, 0x08#8] (oA + 149) ++
                (ldScr 5 u1 ++ emitCPad 32 49 (oA + 219))))))))) (by simp)
        obtain ⟨hbULen, hba2⟩ := blkSplit (oB := oA + 19) hba1 (by simp)
        obtain ⟨hbCalc, hba3⟩ := blkSplit (oB := oA + 28) hba2 (by simp [calc1572])
        obtain ⟨hbHdr72, hba4⟩ := blkSplit (oB := oA + 90) hba3 (by simp)
        obtain ⟨hbF08, hba5⟩ := blkSplit (oB := oA + 149) hba4 (by simp)
        obtain ⟨hbP4, hba6⟩ := blkSplit (oB := oA + 216) hba5 (by simp)
        obtain ⟨hbLd5, hbPadK⟩ := blkSplit (oB := oA + 219) hba6 (by simp)
        have hpq_le6 := u32FldLen_le_6 hpqspk
        let L72 := 1572 + u32FldLen pqspkU
        let xs1 := xs ++ (0x72#8 :: leb (L72 % 2 ^ 64))
        let xs2 := xs1 ++ u32Fld 0x08#8 pqspkU
        let xs3 := xs2 ++ [0x12#8, 0xa1#8, 0x0c#8, 0x08#8]
        have hkem1568_len : kem1568.length = 1568 := by simp only [kem1568, List.length_append, List.length_take, List.length_replicate]; omega
        have hL72_eq : (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)).length = L72 := by
          simp only [L72, List.length_append, List.length_cons, List.length_nil, u32Fld_length, hkem1568_len]; omega
        have hxs_eq : xs3 ++ (kem.take (32 * 49) ++ List.replicate (32 * 49 - kem.length) 0#8) = xs ++ kybWireOut isB pend pqspkU kem1568 := by
          have h1568 : 32 * 49 = 1568 := rfl
          rw [kybWireOut, ite_eq_left hKyb, lenFld, hL72_eq]; simp only [h1568, xs3, xs2, xs1, kem1568, List.cons_append, List.nil_append, List.append_assoc]
        let S1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepScr1 hp c0 c ∧
          c.data.mem (hp + 5) = pKem ∧ c.data.mem (hp + 14) = pqspkU ∧ c.data.regs xA = pqspkU
        let S2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepScr1 hp c0 c ∧
          c.data.mem (hp + 5) = pKem ∧ c.data.mem (hp + 14) = pqspkU ∧ c.data.regs u3 = u32FldLen pqspkU
        let S3 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepScr1 hp c0 c ∧
          c.data.mem (hp + 5) = pKem ∧ c.data.mem (hp + 14) = pqspkU ∧ c.data.regs xA = L72
        let S4 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs1 c ∧ KeepScr1 hp c0 c ∧
          c.data.mem (hp + 5) = pKem ∧ c.data.mem (hp + 14) = pqspkU
        let S5 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs2 c ∧ KeepScr1 hp c0 c ∧ c.data.mem (hp + 5) = pKem
        let S6 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs3 c ∧ KeepScr1 hp c0 c ∧ c.data.mem (hp + 5) = pKem
        let S7 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs3 c ∧ KeepScr1 hp c0 c ∧ c.data.regs u1 = pKem
        have d1 := detLiftEx (recLdScr_det (spec := spec) (M := M) oA 14 xA hbLd14 fp hp m1 q0 isB xs hw (by decide) (by decide) (by decide) hfh15)
          (Pre' := P0) (Post := S1) (fun _ h => h.1)
          (fun _ _ ⟨_, hscr, hs5, _, hs14⟩ ⟨hR', hm', hxA', _⟩ =>
            ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), (congrFun hm' _).trans hs5, (congrFun hm' _).trans hs14, hxA'.trans hs14⟩)
        have d2 := recLiftQ (rec_u32FldLen_det (spec := spec) (M := M) (oA + 3) hbULen fp hp pqspkU m1 q0 isB xs hw hpqspk)
          (Pre' := S1) (Post := S2) (fun _ ⟨hR, _, _, _, hxA⟩ => ⟨hR, hxA⟩)
          (fun _ _ ⟨_, hscr, hs5, hs14, _⟩ ⟨hR', hm', hu3', _⟩ =>
            ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), (congrFun hm' _).trans hs5, (congrFun hm' _).trans hs14, hu3'⟩)
        have d3 : ∃ g, DetB (spec := spec) w M p (oA + 19) 9 S2 g (fun _ c => S3 c) 9 :=
          ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oA + 19) hbCalc).mono'
            (fun _ ⟨_, _, _, _, hu3⟩ => by
              det_simp [calc1572, constByte, hu3]
              exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide),
                fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by omega)⟩)
            (fun _ _ ⟨hR, hscr, hs5, hs14, hu3⟩ _ => ⟨recOutSt_regOnly hR (by rfl), hscr, hs5, hs14, by
              have h1572 : (((98#8).toNat / 16) <<< 4 + (98#8).toNat % 16) <<< 4 + 4 = 1572 := rfl
              det_simp [calc1572, constByte, hu3, L72, h1572]⟩) le_rfl⟩
        have d4 := recLiftQ (emitCLenHdr_det (spec := spec) (M := M) 0x72#8 (oA + 28) hbHdr72 fp hp L72 m1 q0 isB xs hw hfh)
          (Pre' := S3) (Post := S4) (fun _ ⟨hR, _, _, _, hxA⟩ => ⟨hR, hxA⟩)
          (fun _ _ ⟨_, hscr, hs5, hs14, _⟩ ⟨hR', hscr', _⟩ =>
            ⟨hR', keepScr1_trans hscr hscr', (hscr' 5 (by decide) (by decide)).trans hs5, (hscr' 14 (by decide) (by decide)).trans hs14⟩)
        have d5 := recLiftQ (emitScrU32Fld_det (spec := spec) (M := M) 14 0x08#8 (oA + 90) hbF08 fp hp pqspkU m1 q0 isB xs1 hw (by decide) hpqspk hfh)
          (Pre' := S4) (Post := S5) (fun _ ⟨hR, _, _, hs14⟩ => ⟨hR, hs14⟩)
          (fun _ _ ⟨_, hscr, hs5, _⟩ ⟨hR', hscr', _⟩ => ⟨hR', keepScr1_trans hscr hscr', (hscr' 5 (by decide) (by decide)).trans hs5⟩)
        have d6 := recLiftQ (emitCPack_det (spec := spec) (M := M) [0x12#8, 0xa1#8, 0x0c#8, 0x08#8] (oA + 149) hbP4 fp hp m1 q0 isB xs2 hw (by simp) hfh)
          (Pre' := S5) (Post := S6) (fun _ h => h.1)
          (fun _ _ ⟨_, hscr, hs5⟩ ⟨hR', hscr', _⟩ => ⟨hR', keepScr1_trans hscr hscr', (hscr' 5 (by decide) (by decide)).trans hs5⟩)
        have d7 := detLiftEx (recLdScr_det (spec := spec) (M := M) (oA + 216) 5 u1 hbLd5 fp hp m1 q0 isB xs3 hw (by decide) (by decide) (by decide) hfh15)
          (Pre' := S6) (Post := S7) (fun _ h => h.1)
          (fun _ _ ⟨_, hscr, hs5⟩ ⟨hR', hm', hu1', _⟩ => ⟨hR', keepScr1_trans hscr (keepScr1_of_mem_eq hm'), hu1'.trans hs5⟩)
        have d8 := recLiftQ (emitCPad_det (spec := spec) (M := M) 32 49 (oA + 219) hbPadK fp hp hb0 pKem kem m1 q0 isB xs3 hw (by decide) (by decide) (by decide) hblob_kem hf_kem hfh)
          (Pre' := S7) (Post := fun c' => RecOutSt w fp hp m1 q0 isB (xs ++ kybWireOut isB pend pqspkU kem1568) c' ∧ KeepScr1 hp c0 c')
          (fun _ ⟨hR, _, hu1⟩ => ⟨hR, hu1⟩) (fun _ _ ⟨_, hscr, _⟩ ⟨hR', hscr'⟩ => ⟨hxs_eq ▸ hR', keepScr1_trans hscr hscr'⟩)
        exact detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx d1 d2 rfl rfl le_rfl) d3 rfl rfl le_rfl)
          d4 rfl rfl le_rfl) d5 rfl rfl le_rfl) d6 rfl (by simp) le_rfl) d7 rfl rfl le_rfl) d8 rfl rfl (by simp [loadPackBytes]; try omega))
      (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) rfl (by simp) (by simp) (by omega)
  · have hmode_ne : mode ≠ 2 := by dsimp only [mode]; cases pend <;> cases isB <;> simp at hKyb ⊢
    have hkyb_nil : kybWireOut isB pend pqspkU kem1568 = [] := by simp [kybWireOut, hKyb]
    exact recScrIteF (val := mode) (tE := 0) hb' hw (by decide) (fits_64 hw (by decide)) (by decide) (by decide) (by decide) hfh15 hmode_ne
      (fun _ ⟨hR, _, _, hs8, _⟩ => ⟨hR, hs8⟩) hP0K
      (fun hbE => recNil hbE fun _ ⟨hR, hscr, _⟩ => ⟨by simpa [kem1568, hkyb_nil] using hR, hscr⟩)
      (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) rfl (by simp) (by omega)

/-- `scan1BytesCode` lifted to `RecOutSt` (`27` instrs, `15 * pq.length + 13` steps). -/
private theorem rec_scan1Bytes_det (oP : Nat) (hb : BlockAt p oP (scan1BytesCode oP))
    (fp hp a S_pq : Nat) (pq : List (BitVec 8)) (tail : List Bool)
    (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hsl : SliceAt w m1 a hp S_pq ((fl pq ++ [false]) ++ tail)) :
    ∃ g, DetB (spec := spec) w M p oP 27
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.regs xA = a ∧ c.data.regs xS = S_pq)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB xs c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S_pq + 9 * pq.length + 1 ∧
        c'.data.regs xE = pq.length)
      (15 * pq.length + 13) := by
  have hsl_pq : SliceAt w m1 a hp S_pq (fl pq ++ [false]) := hsl.left
  have hfS_end : Fits w (S_pq + 9 * pq.length + 1) := by simpa [List.length_append, fl_length, Nat.add_assoc] using hsl_pq.1
  have hfa_lt : a + (S_pq + 9 * pq.length) / w < hp := hsl_pq.2.1 (S_pq + 9 * pq.length) (by rw [List.length_append, fl_length]; simp)
  have hfa_end : Fits w (a + (S_pq + 9 * pq.length) / w) :=
    fits_mono hfh (by generalize a + (S_pq + 9 * pq.length) / w = z at hfa_lt ⊢; omega)
  refine AutoTemplatesCore.detParamEx' _ (fun c => (c.data.mem, c.data.regs))
    (fun ⟨mc, rs⟩ c => (RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S_pq) ∧
      c.data.mem = mc ∧ c.data.regs = rs) _ (fun _ hc => ⟨hc, rfl, rfl⟩) fun ⟨mc, rs⟩ => by
    by_cases hmc_ok : ∀ x, x < hp → mc x = m1 x
    · have hsl_mc : SliceAt w mc a hp S_pq (fl pq ++ [false]) := hsl_pq.ext_mem hmc_ok
      obtain ⟨g, hg⟩ := scan1Bytes_det (spec := spec) (M := M) oP hb a S_pq pq mc rs q0 hw
        (fun i hi => hsl_mc.2.2 i (by rw [List.length_append, fl_length]; simp; omega)) hfS_end hfa_end
      exact ⟨g, hg.mono'
        (fun _ ⟨⟨hR, hxA, hxS⟩, hm0, hr0⟩ =>
          ⟨hR.1.1, hm0, hR.1.2.2.2.1, hR.1.2.2.2.2.1, hxA, hxS, fun i _ _ _ => congrFun hr0 i⟩)
        (fun _ _ ⟨⟨hR, hxA, _⟩, hm0, hr0⟩ ⟨hq', hmc', hxS', hxE', hrs'⟩ =>
          ⟨recOutSt_of_mem_regs hR (hq'.trans hR.1.1.symm) (hmc'.trans hm0.symm)
              (fun r hr => by rcases (by simpa [recCoreRegs] using hr :
                  r = regFp ∨ r = regHp ∨ r = xW ∨ r = xMask ∨ r = xB ∨ r = xD ∨ r = xP) with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact (hrs' _ (by decide) (by decide) (by decide)).trans (congrFun hr0 _).symm),
            hmc'.trans hm0.symm, (hrs' xA (by decide) (by decide) (by decide)).trans ((congrFun hr0 xA).symm.trans hxA), hxS', hxE'⟩) le_rfl⟩
    · exact AutoTemplatesCore.detVacEx fun _ ⟨⟨hR, _⟩, hm0, _⟩ => hmc_ok (hm0 ▸ hR.1.2.2.2.2.2.2.2.2.1)

/-- `b4Field15Code` spec (`166` instrs): scans & emits Field 15 (`bytesFld 0x7a pq`), leaving
`xA = a`, `xS = S_pq + 9 * pq.length + 1`, and `KeepCore hp`. -/
private theorem b4Field15_det (oP : Nat) (hb : BlockAt p oP (b4Field15Code oP))
    (fp hp a S_pq : Nat) (pq : List (BitVec 8)) (tail : List Bool)
    (m1 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hsl : SliceAt w m1 a hp S_pq ((fl pq ++ [false]) ++ tail)) :
    let outPq := bytesFld 0x7a#8 pq
    ∃ g, DetB (spec := spec) w M p oP 166
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = S_pq)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ outPq) c' ∧
        KeepCore hp c c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S_pq + 9 * pq.length + 1)
      (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outPq).length)) +
        15 * pq.length + 620) := by
  let S_ep := S_pq + 9 * pq.length + 1; let outPq := bytesFld 0x7a#8 pq
  let armPq := emitCLenHdr 0x7a#8 (oP + 42) ++ ldScr 1 xA ++ ldScr 2 xS ++ ldScr 6 xF ++ emitCFramedBytes (oP + 113)
  let saveBlk := stScr 3 xS ++ stScr 6 xE ++ [.copy xA xE, .const u1 0]
  obtain ⟨hbLd12, hbs1⟩ := blkSplit (oB := oP + 6)
    (by unfold b4Field15Code at hb; simpa only [armPq, saveBlk, List.append_assoc] using hb :
      BlockAt p oP ((ldScr 1 xA ++ ldScr 2 xS) ++ (scan1BytesCode (oP + 6) ++
        (saveBlk ++ (iteCode (.eq xA u1) armPq [] (oP + 41) ++ (ldScr 1 xA ++ ldScr 3 xS)))))) (by simp)
  obtain ⟨hbScan, hbs2⟩ := blkSplit (oB := oP + 33) hbs1 (by simp)
  obtain ⟨hbSave, hbs3⟩ := blkSplit (oB := oP + 41) hbs2 (by simp [saveBlk])
  obtain ⟨hbI, hbEnd⟩ := blkSplit (oB := oP + 160) hbs3 (by simp [armPq])
  refine recParam0 fun c0 => ?_
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
    c0.data.mem (hp + 1) = a ∧ c0.data.mem (hp + 2) = S_pq ∧ c.data.regs xA = a ∧ c.data.regs xS = S_pq
  let M2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem = c0.data.mem ∧
    c0.data.mem (hp + 1) = a ∧ c0.data.mem (hp + 2) = S_pq ∧ c.data.regs xS = S_ep ∧ c.data.regs xE = pq.length
  let M3 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ KeepCore hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = S_pq ∧ c.data.mem (hp + 3) = S_ep ∧
    c.data.mem (hp + 6) = pq.length ∧ c.data.regs xA = pq.length ∧ c.data.regs u1 = 0
  let M4 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB (xs ++ outPq) c ∧ KeepCore hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = S_ep
  have dLd12 : ∃ g, DetB (spec := spec) w M p oP 6
      (fun c => (RecOutSt w fp hp m1 q0 isB xs c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = S_pq) ∧ c = c0) g (fun _ c => M1 c) 6 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ oP hbLd12).mono'
      (fun _ ⟨⟨hR, _, _⟩, _⟩ => by det_simp [ldScr, hR.1.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
      (fun _ _ ⟨⟨hR, hs1, hs2⟩, hc0⟩ _ => by subst hc0; exact ⟨recOutSt_regOnly hR (by rfl), rfl, hs1, hs2,
        by det_simp [ldScr, hR.1.2.2.1, hs1], by det_simp [ldScr, hR.1.2.2.1, hs2]⟩) le_rfl⟩
  have dScan := recLiftQ (rec_scan1Bytes_det (spec := spec) (M := M) (oP + 6) hbScan fp hp a S_pq pq tail m1 q0 isB xs hw hfh hsl)
    (Pre' := M1) (Post := M2) (fun _ ⟨hR, _, _, _, hxA, hxS⟩ => ⟨hR, hxA, hxS⟩)
    (fun _ _ ⟨_, hm, hs1, hs2, _, _⟩ ⟨hR', hm', _, hxS', hxE'⟩ => ⟨hR', hm'.trans hm, hs1, hs2, hxS', hxE'⟩)
  have dSave : ∃ g, DetB (spec := spec) w M p (oP + 33) 8 M2 g (fun _ c => M3 c) 8 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oP + 33) hbSave).mono'
      (fun _ ⟨hR, _⟩ => by det_simp [saveBlk, stScr, hR.1.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide)⟩)
      (fun c2 _ ⟨hR, hm0, hs1, hs2, hxS, hxE⟩ _ => by
        have hm : (execs saveBlk c2).data.mem = Function.update (Function.update c0.data.mem (hp + 3) S_ep) (hp + 6) pq.length := by
          det_simp [saveBlk, stScr, hR.1.2.2.1, hm0, hxS, hxE]
        exact ⟨recOutSt_of_scr_keep hR (by rfl) (fun z hz => by rw [hm, hm0, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]),
          fun k hk1 hk16 h2 h3 h6 => by rw [hm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
          by rw [hm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hs1,
          by rw [hm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hs2,
          by rw [hm, Function.update_of_ne (by omega), Function.update_self],
          by rw [hm, Function.update_self], by det_simp [saveBlk, stScr, hxE], by det_simp [saveBlk, stScr]⟩) le_rfl⟩
  have dI : ∃ g, DetB (spec := spec) w M p (oP + 41) 119 M3 g (fun _ c => M4 c)
      (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outPq).length)) + 570) := by
    rcases hpq : pq with _ | ⟨b0, pq'⟩
    · exact recIteT (PreT := M3) (ot := oP + 160) (lt := 0) (tT := 0) hbI
        (fun _ _ ⟨_, _, _, _, _, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hpq])
        (fun hbT => recNil hbT fun _ ⟨hR, hK, hs1, _, hs3, _⟩ => ⟨by simpa [outPq, hpq, bytesFld] using hR, hK, hs1, hs3⟩)
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (by simp [armPq]) rfl (by simp [armPq]) (by simp [outPq, hpq, bytesFld])
    · let pqNe := b0 :: pq'
      have hsl_fl : SliceAt w m1 a hp S_pq (fl pqNe) := by simpa only [hpq] using hsl.left.left
      have hfa_lt : a + (S_pq + 9 * pqNe.length) / w < hp := by
        have h1 := hsl.left.2.1 (S_pq + 9 * pqNe.length); rw [hpq, List.length_append, fl_length] at h1; exact h1 (by dsimp only [pqNe]; simp)
      have hfa_fb : Fits w (a + (S_pq + 9 * pqNe.length) / w + 1) :=
        fits_mono hfh (by generalize a + (S_pq + 9 * pqNe.length) / w = z at hfa_lt ⊢; omega)
      let xsHdr := xs ++ (0x7a#8 :: leb (pqNe.length % 2 ^ 64))
      have hxsHdr_eq : xsHdr ++ pqNe = xs ++ bytesFld 0x7a#8 pqNe := by simp [xsHdr, pqNe, bytesFld, lenFld, List.append_assoc]
      have hxs_le : xs.length ≤ xsHdr.length := by simp only [xsHdr, List.length_append]; omega
      exact recIteF (PreE := M3) (tE := 38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outPq).length)) + 566) hbI
        (fun _ _ ⟨_, _, _, _, _, _, hxA, hu1⟩ => by simp [condHolds, hxA, hu1, hpq])
        (fun hbE => by
          obtain ⟨hbHdr7a, hbe1⟩ := blkSplit (oB := oP + 104) (by simpa only [armPq, List.append_assoc] using hbE :
            BlockAt p (oP + 42) (emitCLenHdr 0x7a#8 (oP + 42) ++ ((ldScr 1 xA ++ ldScr 2 xS ++ ldScr 6 xF) ++ emitCFramedBytes (oP + 113)))) (by simp)
          obtain ⟨hbLd126, hbFB⟩ := blkSplit (oB := oP + 113) hbe1 (by simp)
          let A1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xsHdr c ∧ KeepCore hp c0 c ∧
            c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = S_pq ∧ c.data.mem (hp + 3) = S_ep ∧ c.data.mem (hp + 6) = pqNe.length
          let A2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xsHdr c ∧ KeepCore hp c0 c ∧
            c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 3) = S_ep ∧ c.data.regs xA = a ∧ c.data.regs xS = S_pq ∧ c.data.regs xF = pqNe.length
          have e1 := recLiftQ (emitCLenHdr_det (spec := spec) (M := M) 0x7a#8 (oP + 42) hbHdr7a fp hp pqNe.length m1 q0 isB xs hw hfh)
            (Pre' := M3) (Post := A1) (fun _ ⟨hR, _, _, _, _, _, hxA, _⟩ => ⟨hR, by simpa [pqNe, hpq] using hxA⟩)
            (fun _ _ ⟨_, hK, hs1, hs2, hs3, hs6, _, _⟩ ⟨hR', hscr', _⟩ =>
              ⟨hR', hK.trans (KeepCore.of_keepScr1 hscr'), (hscr' 1 le_rfl (by decide)).trans hs1,
               (hscr' 2 (by decide) (by decide)).trans hs2, (hscr' 3 (by decide) (by decide)).trans hs3,
               (hscr' 6 (by decide) (by decide)).trans (by simpa [pqNe, hpq] using hs6)⟩)
          have e2 : ∃ g, DetB (spec := spec) w M p (oP + 104) 9 A1 g (fun _ c => A2 c) 9 :=
            ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oP + 104) hbLd126).mono'
              (fun _ ⟨hR, _⟩ => by det_simp [ldScr, hR.1.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
              (fun _ _ ⟨hR, hK, hs1, hs2, hs3, hs6⟩ _ => ⟨recOutSt_regOnly hR (by rfl), hK, hs1, hs3,
                by det_simp [ldScr, hR.1.2.2.1, hs1], by det_simp [ldScr, hR.1.2.2.1, hs2], by det_simp [ldScr, hR.1.2.2.1, hs6]⟩) le_rfl⟩
          have e3 := recLiftQ (emitCFramedBytes_det (spec := spec) (M := M) (oP + 113) hbFB fp hp a S_pq pqNe m1 q0 isB xsHdr hw
              (fun i hi => hsl_fl.2.1 i (by rw [fl_length]; exact hi)) (fun i hi => hsl_fl.2.2 i (by rw [fl_length]; exact hi))
              (by simpa [fl_length] using hsl_fl.1) hfa_fb hfh) (Pre' := A2) (Post := M4)
            (fun _ ⟨hR, _, _, _, hxA, hxS, hxF⟩ => ⟨hR, hxA, hxS, hxF⟩)
            (fun _ _ ⟨_, hK, hs1, hs3, _, _, _⟩ ⟨hR', hscr', _⟩ =>
              ⟨by simpa only [outPq, hpq, pqNe] using hxsHdr_eq ▸ hR', hK.trans (KeepCore.of_keepScr1 hscr'),
               (hscr' 1 le_rfl (by decide)).trans hs1, (hscr' 3 (by decide) (by decide)).trans hs3⟩)
          exact detSeqEx (detSeqEx e1 e2 rfl rfl le_rfl) e3 rfl rfl (by
            have hlen_eq : (xsHdr ++ pqNe).length = (xs ++ bytesFld 0x7a#8 pqNe).length := congrArg List.length hxsHdr_eq
            have h1 : xs.length ≤ xsHdr.length := by simp [xsHdr]
            dsimp only [outPq, pqNe] at *; rw [hpq] at *; omega))
        (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩) (fun _ _ ⟨hR, hr⟩ => ⟨recOutSt_goto _ hR, hr⟩)
        (by simp [armPq]) (by simp [armPq]) (by omega)
  have dEnd : ∃ g, DetB (spec := spec) w M p (oP + 160) 6 M4 g
      (fun _ c' => RecOutSt w fp hp m1 q0 isB (xs ++ outPq) c' ∧ KeepCore hp c0 c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S_ep) 6 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oP + 160) hbEnd).mono'
      (fun _ ⟨hR, _⟩ => by det_simp [ldScr, hR.1.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
      (fun _ _ ⟨hR, hK, hs1, hs3⟩ _ => ⟨recOutSt_regOnly hR (by rfl), hK, by det_simp [ldScr, hR.1.2.2.1, hs1], by det_simp [ldScr, hR.1.2.2.1, hs3]⟩) le_rfl⟩
  exact detSeqEx (detSeqEx (detSeqEx (detSeqEx dLd12 dScan rfl rfl le_rfl) dSave rfl rfl le_rfl) dI rfl rfl le_rfl) dEnd rfl rfl (by dsimp only [outPq]; omega)

/-- Stage B4 spec (`1065` instrs): emits Fields 9, 10, 11, 13, 14, 15 and advances `(xA, xS)`
to `(a, S_pend + 1 + 9 * pq.length + 1)` with `KeepCore hp`. -/
theorem segB4_det (o : Nat) (hb : BlockAt p o (segB4Code o))
    (fp hp hb0 a S_pend pEk pKem remReg locReg spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek kem pq : List (BitVec 8)) (tail : List Bool)
    (m1 : Nat → Nat) (q0 : Nat) (isB pend : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (hremR : remReg < 2 ^ 32) (hlocR : locReg < 2 ^ 32)
    (hspk : spkU < 2 ^ 32) (hpqspk : pqspkU < 2 ^ 32)
    (hopk : ∀ u, opkOpt = some u → u < 2 ^ 32)
    (hblob_ek : BlobAt w m1 hb0 hp pEk (BitCodec.encode ek))
    (hf_ek : Fits w (9 * ek.length + 1))
    (hblob_kem : BlobAt w m1 hb0 hp pKem (BitCodec.encode kem))
    (hf_kem : Fits w (9 * kem.length + 1))
    (hsl : SliceAt w m1 a hp S_pend ([pend] ++ ((fl pq ++ [false]) ++ tail))) :
    let mode := if !pend then 0 else if isB then 1 else 2
    let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
    let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
    let outB4 := pendWireOut isB pend spkU opkOpt ek32 ++
      u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg ++ ([0x6a#8, 0x21#8, 0x05#8] ++ ek32) ++
      kybWireOut isB pend pqspkU kem1568 ++ bytesFld 0x7a#8 pq
    ∃ g, DetB (spec := spec) w M p o 1065
      (fun c => RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 4) = pEk ∧ c.data.mem (hp + 5) = pKem ∧
        c.data.mem (hp + 8) = mode ∧ c.data.mem (hp + 9) = remReg ∧
        c.data.mem (hp + 10) = locReg ∧ c.data.mem (hp + 11) = spkU ∧
        c.data.mem (hp + 12) = (if opkOpt.isSome then 1 else 0) ∧
        c.data.mem (hp + 13) = opkOpt.getD 0 ∧ c.data.mem (hp + 14) = pqspkU ∧
        c.data.regs xS = S_pend)
      g
      (fun c c' => RecOutSt w fp hp m1 q0 isB (xs ++ outB4) c' ∧
        KeepCore hp c c' ∧ c'.data.regs xA = a ∧
        c'.data.regs xS = S_pend + 1 + 9 * pq.length + 1)
      (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ outB4).length)) +
        15 * pq.length + 107700) := by
  let mode := if !pend then 0 else if isB then 1 else 2
  let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
  let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
  let S_pq := S_pend + 1
  have hsl_pq : SliceAt w m1 a hp S_pq ((fl pq ++ [false]) ++ tail) := by simpa [S_pq, List.length_singleton] using hsl.right
  have hfSpq : Fits w S_pq := fits_mono hsl_pq.1 (by omega)
  let initB4 := [.const u5 1, .bin .add xS xS u5] ++ stScr 2 xS ++ ([.const u1 0] ++ stScr 3 u1 ++ [.const u4 2])
  obtain ⟨hbInit, hbs1⟩ := blkSplit (oB := o + 10)
    (by unfold segB4Code at hb; simpa only [initB4, List.append_assoc] using hb :
      BlockAt p o (initB4 ++ (b4EkLoop (o + 10) ++ (b4Field14Code (o + 607) ++ b4Field15Code (o + 899))))) (by simp [initB4])
  obtain ⟨hbEk, hbs2⟩ := blkSplit (oB := o + 607) hbs1 (by simp)
  obtain ⟨hbF14, hbF15⟩ := blkSplit (oB := o + 899) hbs2 (by simp)
  let outEk := pendWireOut isB pend spkU opkOpt ek32 ++ u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg ++ ([0x6a#8, 0x21#8, 0x05#8] ++ ek32)
  let xs1 := xs ++ outEk; let xs2 := xs1 ++ kybWireOut isB pend pqspkU kem1568
  have hxs2_le : xs.length ≤ xs2.length := by dsimp only [xs2, xs1]; simp only [List.length_append]; omega
  refine recParam0 fun c0 => ?_
  let CoreKeep (c : RAMCfg numRegs) : Prop := KeepCore hp c0 c ∧ c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = S_pq ∧
    c.data.mem (hp + 5) = pKem ∧ c.data.mem (hp + 8) = mode ∧ c.data.mem (hp + 14) = pqspkU
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs c ∧ CoreKeep c ∧
    c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 4) = pEk ∧ c.data.mem (hp + 9) = remReg ∧
    c.data.mem (hp + 10) = locReg ∧ c.data.mem (hp + 11) = spkU ∧
    c.data.mem (hp + 12) = (if opkOpt.isSome then 1 else 0) ∧ c.data.mem (hp + 13) = opkOpt.getD 0 ∧
    c.data.regs u1 = 0 ∧ c.data.regs u4 = 2
  let M2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs1 c ∧ CoreKeep c
  let M3 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp m1 q0 isB xs2 c ∧ KeepCore hp c0 c ∧
    c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 2) = S_pq
  have dInit : ∃ g, DetB (spec := spec) w M p o 10
      (fun c => (RecOutSt w fp hp m1 q0 isB xs c ∧
        c.data.mem (hp + 1) = a ∧ c.data.mem (hp + 4) = pEk ∧ c.data.mem (hp + 5) = pKem ∧
        c.data.mem (hp + 8) = mode ∧ c.data.mem (hp + 9) = remReg ∧
        c.data.mem (hp + 10) = locReg ∧ c.data.mem (hp + 11) = spkU ∧
        c.data.mem (hp + 12) = (if opkOpt.isSome then 1 else 0) ∧
        c.data.mem (hp + 13) = opkOpt.getD 0 ∧ c.data.mem (hp + 14) = pqspkU ∧
        c.data.regs xS = S_pend) ∧ c = c0) g (fun _ c => M1 c) 10 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hbInit).mono'
      (fun _ ⟨⟨hR, _, _, _, _, _, _, _, _, _, _, hxS⟩, _⟩ => by
        det_simp [initB4, stScr, hR.1.2.2.1, hxS]
        exact ⟨fits_64 hw (by decide), hfSpq, fits_64 hw (by decide), fits_mono hfh (by omega),
          fits_64 hw (by decide), fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide)⟩)
      (fun c _ ⟨⟨hR, hs1, hs4, hs5, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hxS⟩, hc0⟩ _ => by
        subst hc0
        have hm : (execs initB4 c).data.mem = Function.update (Function.update c.data.mem (hp + 2) S_pq) (hp + 3) 0 := by
          det_simp [initB4, stScr, hR.1.2.2.1, hxS, S_pq]
        have hK : KeepCore hp c (execs initB4 c) := fun k hk1 hk16 h2 h3 _ => by
          rw [hm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact ⟨recOutSt_of_scr_keep hR (by rfl) (fun z hz => by rw [hm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]),
          ⟨hK, (hK 1 le_rfl (by decide) (by decide) (by decide) (by decide)).trans hs1,
           by rw [hm, Function.update_of_ne (by omega), Function.update_self],
           (hK 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs5,
           (hK 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs8,
           (hK 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs14⟩,
          by rw [hm, Function.update_self],
          (hK 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4,
          (hK 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs9,
          (hK 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs10,
          (hK 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs11,
          (hK 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs12,
          (hK 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs13,
          by det_simp [initB4, stScr], by det_simp [initB4, stScr]⟩) le_rfl⟩
  have dEk := recLiftQ (b4EkLoop_det (spec := spec) (M := M) (o + 10) hbEk fp hp hb0 pEk remReg locReg spkU opkOpt ek m1 q0 isB pend xs
      hw hfh hremR hlocR hspk hopk hblob_ek hf_ek) (Pre' := M1) (Post := M2)
    (fun _ ⟨hR, ⟨_, _, _, _, hs8, _⟩, hs3, hs4, hs9, hs10, hs11, hs12, hs13, hu1, hu4⟩ =>
      ⟨hR, hs3, hs4, hs8, hs9, hs10, hs11, hs12, hs13, hu1, hu4⟩)
    (fun _ _ ⟨_, ⟨hK, hs1, hs2, hs5, hs8, hs14⟩, _⟩ ⟨hR', hK'⟩ =>
      ⟨hR', hK.trans hK'.toKeepCore, (hK' 1 le_rfl (by decide) (by decide)).trans hs1,
       (hK' 2 (by decide) (by decide) (by decide)).trans hs2, (hK' 5 (by decide) (by decide) (by decide)).trans hs5,
       (hK' 8 (by decide) (by decide) (by decide)).trans hs8, (hK' 14 (by decide) (by decide) (by decide)).trans hs14⟩)
  have dF14 := recLiftQ (b4Field14_det (spec := spec) (M := M) (o + 607) hbF14 fp hp hb0 pKem pqspkU kem m1 q0 isB pend xs1 hw hfh hpqspk hblob_kem hf_kem)
    (Pre' := M2) (Post := M3) (fun _ ⟨hR, _, _, _, hs5, hs8, hs14⟩ => ⟨hR, hs5, hs8, hs14⟩)
    (fun _ _ ⟨_, hK, hs1, hs2, _, _, _⟩ ⟨hR', hscr'⟩ =>
      ⟨hR', hK.trans (KeepCore.of_keepScr1 hscr'), (hscr' 1 le_rfl (by decide)).trans hs1, (hscr' 2 (by decide) (by decide)).trans hs2⟩)
  have dF15 := recLiftQ (b4Field15_det (spec := spec) (M := M) (o + 899) hbF15 fp hp a S_pq pq tail m1 q0 isB xs2 hw hfh hsl_pq)
    (Pre' := M3) (Post := fun c' => RecOutSt w fp hp m1 q0 isB (xs ++ (outEk ++ kybWireOut isB pend pqspkU kem1568 ++ bytesFld 0x7a#8 pq)) c' ∧
      KeepCore hp c0 c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S_pend + 1 + 9 * pq.length + 1)
    (fun _ ⟨hR, _, hs1, hs2⟩ => ⟨hR, hs1, hs2⟩)
    (fun _ _ ⟨_, hK, _, _⟩ ⟨hR', hK', hxA', hxS'⟩ =>
      ⟨by simpa only [xs2, xs1, outEk, ek32, kem1568, List.append_assoc] using hR', hK.trans hK', hxA', hxS'⟩)
  exact detSeqEx (detSeqEx (detSeqEx dInit dEk rfl rfl le_rfl) dF14 rfl rfl le_rfl) dF15 rfl rfl
    (by have hfl_eq : xs2 ++ bytesFld 0x7a#8 pq = xs ++ (outEk ++ kybWireOut isB pend pqspkU kem1568 ++ bytesFld 0x7a#8 pq) := by
          simp [xs2, xs1, List.append_assoc]
        rw [hfl_eq]; dsimp only [outEk, ek32, kem1568]; omega)

private theorem outB1234_eq_sessWireBody (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek32 kem1568 : List (BitVec 8)) (g : GhostState Bytes) :
    let isB := partyToBool g.party
    let remReg := if isB then bobR else regB
    let locReg := if isB then regB else regA
    (u32Fld 0x08#8 g.session.sessionVersion.toNat ++
      ([0x12#8, 0x21#8, 0x05#8] ++ g.session.localIdentity.publicKey.bytes.toList) ++
      (match g.session.remoteIdentity with
       | none => []
       | some r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList) ++
      ([0x22#8, 0x20#8] ++ keyToBytes32 g.session.rootKey) ++
      u32Fld 0x28#8 g.session.previousCounter.toNat) ++
    (scWireOut g.session.senderChain ++
      (g.session.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten) ++
    (pendWireOut isB g.session.pendingPreKey spkU opkOpt ek32 ++
      u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg ++ ([0x6a#8, 0x21#8, 0x05#8] ++ ek32) ++
      kybWireOut isB g.session.pendingPreKey pqspkU kem1568 ++
      bytesFld 0x7a#8 g.session.pqRatchetState) =
      sessWireBody regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g := by
  dsimp only; unfold sessWireBody scWireOut pendWireOut kybWireOut opkWireOut; dsimp only
  rcases g with ⟨party, ⟨ver, locId, remId, rk, prevCtr, sc, rcs, pend, pq⟩, epoch, chainEpochs⟩; dsimp only
  cases remId <;> cases sc <;> cases pend <;> cases party <;> cases opkOpt <;>
    simp only [partyToBool, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.not_true,
      Bool.not_false, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil, List.append_assoc]

/-- Complete Stage (b) spec (`2661` instrs, `≤ 29350000 + 775 * ghostStIo g` steps):
emits `encodeRecordUnderExtras (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g`
into `RecOutSt` at `hp1`, positioning `(xA, xS)` at `BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs`
and preserving `KeepCore hp1` (`s1 = a_g`, `s7 = hp0 + 16`, `s15 = rcs.length`). -/
theorem stageB_det {ℓ : Nat} {Pt : Type} (o : Nat) (hb : BlockAt p o (stageBCode o))
    (fp hp0 hb0 q0 pGhost pEk pKem : Nat) (m1 : Nat → Nat)
    (regIdA regIdB bobRemoteRegId : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (g : GhostState Bytes)
    (hw : 64 ≤ w) (_hhb1 : hb0 ≤ hp0 + 16 + tblSize g.session.receiverChains)
    (hfhB : Fits w (hp0 + 16 + tblSize g.session.receiverChains + 108020))
    (hbEk : BlobAt w m1 hb0 (hp0 + 16 + tblSize g.session.receiverChains) pEk
      (BitCodec.encode (ofU8 hdr.2.1)))
    (hfEk : Fits w (9 * (ofU8 hdr.2.1).length + 1))
    (hbKem : BlobAt w m1 hb0 (hp0 + 16 + tblSize g.session.receiverChains) pKem
      (BitCodec.encode (ofU8 hdr.2.2.2.2.2)))
    (hfKem : Fits w (9 * (ofU8 hdr.2.2.2.2.2).length + 1))
    (hbGhost : BlobAt w m1 hb0 (hp0 + 16 + tblSize g.session.receiverChains) pGhost
      (BitCodec.encode g))
    (hfGhost : Fits w (BitCodec.encode g).length)
    (hRcTbl : RcTableAt m1 (hp0 + 16)
      (1 + 288 + (match g.session.remoteIdentity with | none => 1 | some _ => 257) +
        288 + (BitCodec.encode g.session.senderChain).length)
      g.session.receiverChains) :
    let hp1 := hp0 + 16 + tblSize g.session.receiverChains
    let a_g := pGhost + 1
    let ek := ofU8 hdr.2.1
    let kem := ofU8 hdr.2.2.2.2.2
    let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
    let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
    let spkU := hdr.2.2.1.toNat
    let opkOpt := hdr.2.2.2.1.map UInt32.toNat
    let pqspkU := hdr.2.2.2.2.1.toNat
    let totLen := (sessWireBody regIdA.toNat regIdB.toNat bobRemoteRegId.toNat
      spkU pqspkU opkOpt ek32 kem1568 g).length
    let isB := partyToBool g.party
    let mode := if !g.session.pendingPreKey then 0 else if isB then 1 else 2
    let remReg := if isB then bobRemoteRegId.toNat else regIdB.toNat
    let locReg := if isB then regIdB.toNat else regIdA.toNat
    let remBits := match g.session.remoteIdentity with | none => 1 | some _ => 257
    let S_rcs := 1 + 288 + remBits + 288 + (BitCodec.encode g.session.senderChain).length
    let S_ep := S_rcs + (BitCodec.encode g.session.receiverChains).length + 1 +
      9 * g.session.pqRatchetState.length + 1
    let wireBytes := encodeRecordUnderExtras
      (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g
    ∃ gB, DetB (spec := spec) w M p o 2661
      (fun c => RecOutSt w fp hp1 m1 q0 isB [] c ∧
        c.data.regs xA = a_g ∧ c.data.regs xS = 1 ∧
        c.data.mem (hp1 + 1) = a_g ∧ c.data.mem (hp1 + 3) = totLen ∧
        c.data.mem (hp1 + 4) = pEk ∧ c.data.mem (hp1 + 5) = pKem ∧
        c.data.mem (hp1 + 6) = hp0 + 16 ∧ c.data.mem (hp1 + 8) = mode ∧
        c.data.mem (hp1 + 9) = remReg ∧ c.data.mem (hp1 + 10) = locReg ∧
        c.data.mem (hp1 + 11) = spkU ∧
        c.data.mem (hp1 + 12) = (if opkOpt.isSome then 1 else 0) ∧
        c.data.mem (hp1 + 13) = opkOpt.getD 0 ∧ c.data.mem (hp1 + 14) = pqspkU)
      gB
      (fun c c' => RecOutSt w fp hp1 m1 q0 isB wireBytes c' ∧
        KeepCore hp1 c c' ∧ c'.data.regs xA = a_g ∧ c'.data.regs xS = S_ep)
      (29350000 + 775 * ghostStIo g) := by
  have hw0 : 0 < w := by omega
  let hp1 := hp0 + 16 + tblSize g.session.receiverChains; let a_g := pGhost + 1
  let ek := ofU8 hdr.2.1; let kem := ofU8 hdr.2.2.2.2.2
  let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
  let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
  let spkU := hdr.2.2.1.toNat; let opkOpt := hdr.2.2.2.1.map UInt32.toNat; let pqspkU := hdr.2.2.2.2.1.toNat
  let totLen := (sessWireBody regIdA.toNat regIdB.toNat bobRemoteRegId.toNat spkU pqspkU opkOpt ek32 kem1568 g).length
  let isB := partyToBool g.party; let mode := if !g.session.pendingPreKey then 0 else if isB then 1 else 2
  let remReg := if isB then bobRemoteRegId.toNat else regIdB.toNat
  let locReg := if isB then regIdB.toNat else regIdA.toNat
  have hopk_lt : ∀ u, opkOpt = some u → u < 2 ^ 32 := fun u hu => by
    dsimp only [opkOpt] at hu; rcases ho : hdr.2.2.2.1 with _ | v
    · simp [ho] at hu
    · simp only [ho, Option.map_some, Option.some.injEq] at hu; exact hu ▸ v.toBitVec.isLt
  have hremR_lt : remReg < 2 ^ 32 := by dsimp only [remReg]; cases isB <;> [exact regIdB.isLt; exact bobRemoteRegId.isLt]
  have hlocR_lt : locReg < 2 ^ 32 := by dsimp only [locReg]; cases isB <;> [exact regIdA.isLt; exact regIdB.isLt]
  have hsl0 : SliceAt w m1 a_g hp1 0 (BitCodec.encode g) := SliceAt.of_blob hw0 hbGhost hfGhost
  rw [encode_ghostState_eq] at hsl0; have hsl1 := hsl0.right; simp only [List.length_singleton, Nat.zero_add] at hsl1
  let remBits := match g.session.remoteIdentity with | none => 1 | some _ => 257
  have hrem_enc : (BitCodec.encode g.session.remoteIdentity).length = remBits := by
    dsimp only [remBits]; cases g.session.remoteIdentity <;> simp [encode_opt_none, encode_opt_some, encode_idKey_len]
  let S_sc := 1 + 288 + remBits + 288
  have hsl2 : SliceAt w m1 a_g hp1 S_sc
      (BitCodec.encode g.session.senderChain ++ (BitCodec.encode g.session.receiverChains ++
        ([g.session.pendingPreKey] ++ ((fl g.session.pqRatchetState ++ [false]) ++ (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs))))) := by
    simpa [S_sc, encode_bv_length, encode_idKey_len, hrem_enc, Nat.add_assoc] using hsl1.right.right.right.right.right
  let S_rcs := S_sc + (BitCodec.encode g.session.senderChain).length; have hsl3 := hsl2.right
  let S_pend := S_rcs + (BitCodec.encode g.session.receiverChains).length; have hsl4 := hsl3.right
  obtain ⟨hblk0, hbs1⟩ := blkSplit (oB := o + 68)
    (by unfold stageBCode at hb; simpa only [List.append_assoc] using hb :
      BlockAt p o (segB0Code o ++ (segB1Code (o + 68) ++ (segB23Code (o + 540) ++ segB4Code (o + 1596))))) (by simp)
  obtain ⟨hb1, hbs2⟩ := blkSplit (oB := o + 540) hbs1 (by simp)
  obtain ⟨hb23, hb4⟩ := blkSplit (oB := o + 1596) hbs2 (by simp)
  let xs0 := 0x0a#8 :: leb (totLen % 2 ^ 64)
  let outB1 := u32Fld 0x08#8 g.session.sessionVersion.toNat ++
    ([0x12#8, 0x21#8, 0x05#8] ++ g.session.localIdentity.publicKey.bytes.toList) ++
    (match g.session.remoteIdentity with | none => [] | some r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList) ++
    ([0x22#8, 0x20#8] ++ keyToBytes32 g.session.rootKey) ++ u32Fld 0x28#8 g.session.previousCounter.toNat
  let xs1 := xs0 ++ outB1
  let outB23 := scWireOut g.session.senderChain ++ (g.session.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten
  let xs2 := xs1 ++ outB23
  let outB4 := pendWireOut isB g.session.pendingPreKey spkU opkOpt ek32 ++ u32Fld 0x50#8 remReg ++ u32Fld 0x58#8 locReg ++
    ([0x6a#8, 0x21#8, 0x05#8] ++ ek32) ++ kybWireOut isB g.session.pendingPreKey pqspkU kem1568 ++ bytesFld 0x7a#8 g.session.pqRatchetState
  have hwire_eq : xs2 ++ outB4 = encodeRecordUnderExtras (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g := by
    rw [← lenFld_sessWireBody_eq (ℓ := ℓ) (Pt := Pt) regIdA regIdB bobRemoteRegId hdr g]
    have hbody_eq := outB1234_eq_sessWireBody regIdA.toNat regIdB.toNat bobRemoteRegId.toNat spkU pqspkU opkOpt ek32 kem1568 g
    calc xs2 ++ outB4 = xs0 ++ (outB1 ++ outB23 ++ outB4) := by dsimp only [xs2, xs1]; simp only [List.append_assoc]
      _ = lenFld 0x0a#8 (sessWireBody regIdA.toNat regIdB.toNat bobRemoteRegId.toNat spkU pqspkU opkOpt ek32 kem1568 g) := by
          rw [hbody_eq]; dsimp only [xs0, totLen, spkU, opkOpt, pqspkU, ek, kem, ek32, kem1568]; rw [lenFld]
  have hrem_chain : recCapBytes - (xs2 ++ outB4).length ≤ recCapBytes - xs2.length ∧
      recCapBytes - xs2.length ≤ recCapBytes - xs1.length := by dsimp only [xs2, xs1]; simp only [List.length_append]; omega
  have hio_b : 775 * rcsIoSum g.session.receiverChains + 15 * g.session.pqRatchetState.length ≤ 775 * ghostStIo g := by
    rw [rcsIoSum_eq]; unfold ghostStIo; omega
  have hxS2_eq : 1 + 288 + (if g.session.remoteIdentity.isSome then 257 else 1) + 288 = S_sc := by
    dsimp only [S_sc, remBits]; cases g.session.remoteIdentity <;> rfl
  have houtB1_eq : xs0 ++ (u32Fld 0x08#8 g.session.sessionVersion.toNat ++
      ([0x12#8, 0x21#8, 0x05#8] ++ g.session.localIdentity.publicKey.bytes.toList) ++
      (g.session.remoteIdentity.map (fun r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList)).getD [] ++
      ([0x22#8, 0x20#8] ++ keyToBytes32 g.session.rootKey) ++ u32Fld 0x28#8 g.session.previousCounter.toNat) = xs1 := by
    dsimp only [xs1, outB1]; cases g.session.remoteIdentity <;> rfl
  refine recParam0 fun c0 => ?_
  let B4Scr (c : RAMCfg numRegs) : Prop := c.data.mem (hp1 + 1) = a_g ∧ c.data.mem (hp1 + 4) = pEk ∧ c.data.mem (hp1 + 5) = pKem ∧
    c.data.mem (hp1 + 8) = mode ∧ c.data.mem (hp1 + 9) = remReg ∧ c.data.mem (hp1 + 10) = locReg ∧
    c.data.mem (hp1 + 11) = spkU ∧ c.data.mem (hp1 + 12) = (if opkOpt.isSome then 1 else 0) ∧
    c.data.mem (hp1 + 13) = opkOpt.getD 0 ∧ c.data.mem (hp1 + 14) = pqspkU
  have hB4K : ∀ {c c'}, B4Scr c → KeepCore hp1 c c' → B4Scr c' :=
    fun ⟨s1, s4, s5, s8, s9, s10, s11, s12, s13, s14⟩ hK =>
      ⟨(hK 1 le_rfl (by decide) (by decide) (by decide) (by decide)).trans s1,
       (hK 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s4,
       (hK 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s5,
       (hK 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s8,
       (hK 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s9,
       (hK 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s10,
       (hK 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s11,
       (hK 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s12,
       (hK 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s13,
       (hK 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans s14⟩
  let M1 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp1 m1 q0 isB xs0 c ∧ KeepCore hp1 c0 c ∧ B4Scr c ∧
    c.data.mem (hp1 + 6) = hp0 + 16 ∧ c.data.regs xA = a_g ∧ c.data.regs xS = 1
  let M2 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp1 m1 q0 isB xs1 c ∧ KeepCore hp1 c0 c ∧ B4Scr c ∧
    c.data.mem (hp1 + 6) = hp0 + 16 ∧ c.data.regs xA = a_g ∧ c.data.regs xS = S_sc
  let M3 (c : RAMCfg numRegs) : Prop := RecOutSt w fp hp1 m1 q0 isB xs2 c ∧ KeepCore hp1 c0 c ∧ B4Scr c ∧ c.data.regs xS = S_pend
  have d0 := recLiftQ (segB0_det (spec := spec) (M := M) o hblk0 fp hp1 a_g totLen 1 m1 q0 isB hw hfhB)
    (Pre' := fun c => (RecOutSt w fp hp1 m1 q0 isB [] c ∧ c.data.regs xA = a_g ∧ c.data.regs xS = 1 ∧
      c.data.mem (hp1 + 1) = a_g ∧ c.data.mem (hp1 + 3) = totLen ∧ c.data.mem (hp1 + 4) = pEk ∧ c.data.mem (hp1 + 5) = pKem ∧
      c.data.mem (hp1 + 6) = hp0 + 16 ∧ c.data.mem (hp1 + 8) = mode ∧ c.data.mem (hp1 + 9) = remReg ∧ c.data.mem (hp1 + 10) = locReg ∧
      c.data.mem (hp1 + 11) = spkU ∧ c.data.mem (hp1 + 12) = (if opkOpt.isSome then 1 else 0) ∧
      c.data.mem (hp1 + 13) = opkOpt.getD 0 ∧ c.data.mem (hp1 + 14) = pqspkU) ∧ c = c0) (Post := M1)
    (fun _ ⟨⟨hR, _, hxS, hs1, hs3, _⟩, _⟩ => ⟨hR, hs1, hs3, hxS⟩)
    (fun _ _ ⟨⟨_, _, _, hs1, _, hs4, hs5, hs6, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩, hc0⟩ ⟨hR', hscr', hxA', hxS'⟩ => by
      subst hc0; have hK := KeepCore.of_keepScr1 hscr'
      exact ⟨hR', hK, hB4K ⟨hs1, hs4, hs5, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩ hK, (hscr' 6 (by decide) (by decide)).trans hs6, hxA', hxS'⟩)
  have d1 := recLiftQ (segB1_det (spec := spec) (M := M) (o + 68) hb1 fp hp1 a_g 1 m1 q0 isB g.session.sessionVersion g.session.previousCounter
      g.session.localIdentity g.session.remoteIdentity g.session.rootKey
      (BitCodec.encode g.session.senderChain ++ (BitCodec.encode g.session.receiverChains ++
        ([g.session.pendingPreKey] ++ ((fl g.session.pqRatchetState ++ [false]) ++ (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs)))))
      xs0 hw hfhB hsl1) (Pre' := M1) (Post := M2) (fun _ ⟨hR, _, hB4, _, hxA, hxS⟩ => ⟨hR, hB4.1, hxA, hxS⟩)
    (fun _ _ ⟨_, hK, hB4, hs6, _, _⟩ ⟨hR', hK', hxA', hxS'⟩ =>
      ⟨houtB1_eq ▸ hR', hK.trans hK'.toKeepCore, hB4K hB4 hK'.toKeepCore, (hK' 6 (by decide) (by decide) (by decide)).trans hs6, hxA', hxS'.trans hxS2_eq⟩)
  have d23 := recLiftQ (segB23_det (spec := spec) (M := M) (o + 540) hb23 fp hp1 a_g (hp0 + 16) S_sc g.session.senderChain g.session.receiverChains
      ([g.session.pendingPreKey] ++ ((fl g.session.pqRatchetState ++ [false]) ++ (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs)))
      m1 q0 isB xs1 hw hfhB (by dsimp only [hp1]; omega) hRcTbl hsl2) (Pre' := M2) (Post := M3)
    (fun _ ⟨hR, _, hB4, hs6, hxA, hxS⟩ => ⟨hR, hB4.1, hs6, hxA, hxS⟩)
    (fun _ _ ⟨_, hK, hB4, _, _, _⟩ ⟨hR', hK', _, hxS'⟩ => ⟨hR', hK.trans hK', hB4K hB4 hK', hxS'⟩)
  have d4 := recLiftQ (segB4_det (spec := spec) (M := M) (o + 1596) hb4 fp hp1 hb0 a_g S_pend pEk pKem remReg locReg spkU pqspkU opkOpt ek kem
      g.session.pqRatchetState (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs) m1 q0 isB g.session.pendingPreKey
      xs2 hw hfhB hremR_lt hlocR_lt hdr.2.2.1.toBitVec.isLt hdr.2.2.2.2.1.toBitVec.isLt hopk_lt hbEk hfEk hbKem hfKem hsl4)
    (Pre' := M3) (Post := fun c' => RecOutSt w fp hp1 m1 q0 isB (encodeRecordUnderExtras (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g) c' ∧
      KeepCore hp1 c0 c' ∧ c'.data.regs xA = a_g ∧ c'.data.regs xS = S_pend + 1 + 9 * g.session.pqRatchetState.length + 1)
    (fun _ ⟨hR, _, ⟨s1, s4, s5, s8, s9, s10, s11, s12, s13, s14⟩, hxS⟩ => ⟨hR, s1, s4, s5, s8, s9, s10, s11, s12, s13, s14, hxS⟩)
    (fun _ _ ⟨_, hK, _, _⟩ ⟨hR', hK', hxA', hxS'⟩ => ⟨hwire_eq ▸ hR', hK.trans hK', hxA', hxS'⟩)
  exact detSeqEx (detSeqEx (detSeqEx d0 d1 rfl rfl le_rfl) d23 rfl rfl le_rfl) d4 rfl rfl
    (by have hcap : recCapBytes = 768000 := rfl; dsimp only [xs2, outB23, outB4, ek32, kem1568] at hrem_chain ⊢; omega)

end StageBSpecs

/-! ## 5. Stage (c) (`EpochGhost` trailer & blob close) and combined `stageBC_det` -/

section StageCSpecs

set_option linter.unusedSimpArgs false

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem rcs_length_le_tblSize :
    ∀ rcs : List ReceiverChain, rcs.length ≤ tblSize rcs
  | [] => by simp [tblSize]
  | rc :: rcs => by
    simp only [List.length_cons, tblSize]
    have := rcs_length_le_tblSize rcs
    omega

private theorem encode_chains_length_le :
    ∀ cs : List (PublicKey × Nat),
      (BitCodec.encode cs).length ≤ 1 + 512 * (cs.map fun x => 3 + bits x.2 / 256).sum
  | [] => by simp [encode_list_nil]
  | x :: cs => by
    rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton]
    have hx : (BitCodec.encode x).length = 256 + (BitCodec.encode x.2).length := by
      change (BitCodec.encode x.1 ++ BitCodec.encode x.2).length = _
      rw [List.length_append, encode_pk_len]
    rw [hx]
    have hnat := encode_nat_length_le x.2
    have hrest := encode_chains_length_le cs
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Bit-length bound `(BitCodec.encode bs).length ≤ 512 * binStIo bs` for any `BinState`. -/
theorem encode_binState_length_le (bs : BinState) :
    (BitCodec.encode bs).length ≤ 512 * binStIo bs := by
  have hp_len : (BitCodec.encode bs.party).length = 1 := by
    cases bs.party <;> rfl
  have hby_len : (BitCodec.encode bs.bytes).length = 9 * bs.bytes.length + 1 := by
    rw [encode_eq_fl, List.length_append, fl_length, List.length_singleton]
  have hep_len := encode_nat_length_le bs.epochs.epoch
  have hch_len := encode_chains_length_le bs.epochs.chains
  change (BitCodec.encode bs.party ++
    (BitCodec.encode bs.bytes ++
      (BitCodec.encode bs.epochs.epoch ++ BitCodec.encode bs.epochs.chains))).length ≤ _
  simp only [List.length_append, hp_len, hby_len]
  unfold binStIo
  omega

private theorem app_rdBit_det (o a S : Nat) (hb : BlockAt p o rdBitCode)
    (fp hp : Nat) (m1 : Nat → Nat) (q0 : Nat) (b : Bool) (rest out : List Bool)
    (hw : 64 ≤ w) (hfh : Fits w (hp + 20))
    (hsl : SliceAt w m1 a hp S ([b] ++ rest)) :
    DetB (spec := spec) w M p o 9
      (fun c => AppendSt17 w fp hp m1 q0 out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (execs rdBitCode)
      (fun c c' => AppendSt17 w fp hp m1 q0 out c' ∧
        c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = b.toNat ∧ c'.data.regs u4 = 0)
      9 := by
  have hsl_b : SliceAt w m1 a hp S [b] := hsl.left
  have hfa : Fits w (a + S / w) :=
    hsl_b.fits_addr0 (by simp) (fits_mono hfh (by omega))
  have hfS : Fits w S := fits_mono hsl_b.1 (by omega)
  refine (rdBit_det (spec := spec) (M := M) o hb a S hw hfa hfS).mono'
    (fun _ ⟨hA, hxA, hxS⟩ => ⟨hA.2.2.2.1, hA.2.2.2.2.1, hxA, hxS⟩)
    (fun c _ ⟨hA, _, _⟩ ⟨hq, hm, hK, hu3, hu4⟩ => ?_)
    le_rfl
  have hsl_c : SliceAt w c.data.mem a hp S [b] :=
    hsl_b.ext_mem hA.2.2.2.2.2.2.2.2.1
  exact ⟨appendSt17_preserve_mem hA hq hm (fun i hi => hK i hi.lt11),
    hm, hK, hu3.trans (rdBit_of_slice hsl_c), hu4⟩

private theorem appendSt17_of_scr_keep {code : List (RAMInstr numRegs)} {fp hp : Nat}
    {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (hA : AppendSt17 w fp hp m0 q0 bs c)
    (hAv : Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.AvoidRegs
      [regFp, regHp, xW, xMask, xB, xD, xP] code = true)
    (hk : ∀ z, ¬(hp ≤ z ∧ z < hp + 16) → (execs code c).data.mem z = c.data.mem z) :
    AppendSt17 w fp hp m0 q0 bs (execs code c) := by
  have hr := Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore.execs_avoidRegs
    [regFp, regHp, xW, xMask, xB, xD, xP] code c hAv
  obtain ⟨hq, hfp, hhp, hW, hM, hB, hD, hP, hlo, hbits, hinv⟩ := hA
  exact ⟨(execs_queries code c).trans hq, (hr regFp (by decide)).trans hfp,
    (hr regHp (by decide)).trans hhp, (hr xW (by decide)).trans hW,
    (hr xMask (by decide)).trans hM, (hr xB (by decide)).trans hB,
    (hr xD (by decide)).trans hD, (hr xP (by decide)).trans hP,
    fun x hx => (hk x (by omega)).trans (hlo x hx),
    fun i hi => by unfold sb; rw [hk _ (by generalize i / w = q; omega)]; exact hbits i hi,
    by rw [hk _ (by generalize bs.length / w = q; omega)]; exact hinv⟩

/-- `zipProbeCode` spec (`17` instrs, `17` steps). -/
private theorem zipProbe_det (o : Nat) (hb : BlockAt p o zipProbeCode)
    (fp hp a S remRcs : Nat) (ces : List Nat) (out : List Bool)
    (m1 : Nat → Nat) (q0 : Nat) (hw : 64 ≤ w) (hfh : Fits w (hp + 20))
    (hsl : SliceAt w m1 a hp S (BitCodec.encode ces)) :
    ∃ g, DetB (spec := spec) w M p o 17
      (fun c => AppendSt17 w fp hp m1 q0 out c ∧
        c.data.mem (hp + 15) = remRcs ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      g
      (fun c c' => AppendSt17 w fp hp m1 q0 out c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S ∧
        c'.data.regs u3 = (if 0 < remRcs && !ces.isEmpty then 1 else 0) ∧ c'.data.regs u4 = 0)
      17 := by
  obtain ⟨rest_ces, hsl_tag⟩ := slice_list_tag (by simpa using hsl : SliceAt w m1 a hp S (BitCodec.encode ces ++ []))
  let probeTail := ldScr 15 u1 ++ [.const u2 1, .bin .sub u1 u2 u1, .bin .sub u1 u2 u1, .bin .mul u3 u1 u3, .const u4 0]
  obtain ⟨hbRB, hbTl⟩ := blkSplit (oB := o + 9)
    (by unfold zipProbeCode at hb; simpa only [probeTail, List.append_assoc] using hb : BlockAt p o (rdBitCode ++ probeTail)) (by simp)
  refine recParam0 fun c0 => ?_
  let M1 (c : RAMCfg numRegs) : Prop := AppendSt17 w fp hp m1 q0 out c ∧ c.data.mem = c0.data.mem ∧
    c.data.mem (hp + 15) = remRcs ∧ c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs u3 = (!ces.isEmpty).toNat
  have dRB := detLiftEx (app_rdBit_det (spec := spec) (M := M) o a S hbRB fp hp m1 q0 (!ces.isEmpty) rest_ces out hw hfh hsl_tag)
    (Pre' := fun c => (AppendSt17 w fp hp m1 q0 out c ∧ c.data.mem (hp + 15) = remRcs ∧ c.data.regs xA = a ∧ c.data.regs xS = S) ∧ c = c0)
    (Post := M1) (fun _ ⟨⟨hA, _, hxA, hxS⟩, _⟩ => ⟨hA, hxA, hxS⟩)
    (fun _ _ ⟨⟨_, hs15, hxA, hxS⟩, hc0⟩ ⟨hA', hm', hK', hu3', _⟩ => by
      subst hc0; exact ⟨hA', hm', (congrFun hm' _).trans hs15, (hK' xA (by decide)).trans hxA, (hK' xS (by decide)).trans hxS, hu3'⟩)
  have dTl : ∃ g, DetB (spec := spec) w M p (o + 9) 8 M1 g
      (fun _ c' => AppendSt17 w fp hp m1 q0 out c' ∧ c'.data.mem = c0.data.mem ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S ∧
        c'.data.regs u3 = (if 0 < remRcs && !ces.isEmpty then 1 else 0) ∧ c'.data.regs u4 = 0) 8 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 9) hbTl).mono'
      (fun _ ⟨hA, _, hs15, _, _, hu3⟩ => by
        have hb_le : (!ces.isEmpty).toNat ≤ 1 := by cases ces <;> simp
        have hmul_le : (1 - (1 - remRcs)) * (!ces.isEmpty).toNat ≤ 1 := by cases remRcs <;> cases ces <;> simp
        det_simp [probeTail, ldScr, hA.2.2.1, hs15, hu3]
        exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), fits_64 hw (by omega),
          fits_64 hw (by omega), fits_64 hw (by omega), fits_64 hw (by decide)⟩)
      (fun _ _ ⟨hA, hm, hs15, hxA, hxS, hu3⟩ _ =>
        ⟨appendSt17_regOnly hA (by rfl), hm, by det_simp [probeTail, ldScr, hxA], by det_simp [probeTail, ldScr, hxS],
         by cases remRcs <;> cases ces <;> (det_simp [probeTail, ldScr, hA.2.2.1, hs15, hu3]; try simp), by det_simp [probeTail, ldScr]⟩) le_rfl⟩
  exact detSeqEx dRB dTl rfl rfl (by omega)

/-- `zipSrkStep` spec (`103` instrs, `525` steps). -/
private theorem zipSrkStep_det (oZ : Nat) (hb : BlockAt p oZ (zipSrkStep oZ))
    (fp hp a q S : Nat) (srk : PublicKey) (srks : List PublicKey) (out : List Bool)
    (m1 : Nat → Nat) (q0 : Nat) (hw : 64 ≤ w)
    (hfS1 : Fits w (S + 1)) (hsrks_le : (srk :: srks).length ≤ hp)
    (hfh_out : Fits w (hp + 20 + (out.length + 257)))
    (hsrk : SrkTableAt w m1 a hp q (srk :: srks)) :
    ∃ g, DetB (spec := spec) w M p oZ 103
      (fun c => AppendSt17 w fp hp m1 q0 out c ∧
        c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 7) = q ∧
        c.data.mem (hp + 15) = (srk :: srks).length ∧
        c.data.regs xA = a ∧ c.data.regs xS = S)
      g
      (fun _ c' => AppendSt17 w fp hp m1 q0 (out ++ ([true] ++ BitCodec.encode srk)) c' ∧
        c'.data.mem (hp + 3) = 0 ∧ c'.data.mem (hp + 7) = m1 (q + 2) ∧
        c'.data.mem (hp + 15) = srks.length ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S + 1)
      525 := by
  obtain ⟨hq2_lt, hsl_srk, _⟩ := hsrk
  have hsrk_len : (BitCodec.encode srk).length = 256 := encode_pk_len srk
  let preZ := [.const u5 1, .bin .add u1 xS u5] ++ stScr 2 u1 ++ (ldScr 15 u1 ++ [.const u5 1, .bin .sub u1 u1 u5] ++ stScr 15 u1)
  let ldSrk := ldScr 7 u1 ++ [.const u5 1, .bin .add u2 u1 u5, .load xS u2, .const u5 2, .bin .add u2 u1 u5, .load u2 u2] ++ stScr 7 u2
  obtain ⟨hbPre, hbs1⟩ := blkSplit (oB := oZ + 13)
    (by unfold zipSrkStep at hb; simpa only [preZ, ldSrk, List.append_assoc] using hb :
      BlockAt p oZ (preZ ++ (emitTrue17Code ++ (ldSrk ++ (copyRaw256Code (oZ + 42) ++ ldScr 2 xS))))) (by simp [preZ])
  obtain ⟨hbT17, hbs2⟩ := blkSplit (oB := oZ + 30) hbs1 (by simp)
  obtain ⟨hbLdSrk, hbs3⟩ := blkSplit (oB := oZ + 42) hbs2 (by simp [ldSrk])
  obtain ⟨hbCp256, hbLd2⟩ := blkSplit (oB := oZ + 100) hbs3 (by simp)
  have hfh20 : Fits w (hp + 20) := fits_mono hfh_out (by omega)
  have hf_div0 : out.length / w ≤ out.length := Nat.div_le_self _ _
  let out1 := out ++ [true]; let out2 := out1 ++ BitCodec.encode srk
  have hout1_len : out1.length = out.length + 1 := by simp [out1]
  have hf_div256 : (out1.length + 256) / w ≤ out1.length + 256 := Nat.div_le_self _ _
  let M1 (c : RAMCfg numRegs) : Prop := AppendSt17 w fp hp m1 q0 out c ∧ c.data.mem (hp + 2) = S + 1 ∧
    c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 7) = q ∧ c.data.mem (hp + 15) = srks.length ∧ c.data.regs xA = a
  let M2 (c : RAMCfg numRegs) : Prop := AppendSt17 w fp hp m1 q0 out1 c ∧ c.data.mem (hp + 2) = S + 1 ∧
    c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 7) = q ∧ c.data.mem (hp + 15) = srks.length ∧ c.data.regs xA = a
  let M3 (c : RAMCfg numRegs) : Prop := AppendSt17 w fp hp m1 q0 out1 c ∧ c.data.mem (hp + 2) = S + 1 ∧
    c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 7) = m1 (q + 2) ∧ c.data.mem (hp + 15) = srks.length ∧
    c.data.regs xA = a ∧ c.data.regs xS = m1 (q + 1)
  let M4 (c : RAMCfg numRegs) : Prop := AppendSt17 w fp hp m1 q0 out2 c ∧ c.data.mem (hp + 2) = S + 1 ∧
    c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 7) = m1 (q + 2) ∧ c.data.mem (hp + 15) = srks.length ∧ c.data.regs xA = a
  have dPre : ∃ g, DetB (spec := spec) w M p oZ 13
      (fun c => AppendSt17 w fp hp m1 q0 out c ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 7) = q ∧
        c.data.mem (hp + 15) = (srk :: srks).length ∧ c.data.regs xA = a ∧ c.data.regs xS = S) g (fun _ c => M1 c) 13 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ oZ hbPre).mono'
      (fun _ ⟨hA, _, _, hs15, _, hxS⟩ => by
        simp only [List.length_cons] at hsrks_le
        det_simp [preZ, stScr, ldScr, hA.2.2.1, hs15, hxS, show hp + 15 ≠ hp + 2 by omega]
        exact ⟨fits_64 hw (by decide), hfS1, fits_64 hw (by decide), fits_mono hfh20 (by omega),
          fits_64 hw (by decide), fits_mono hfh20 (by omega), fits_64 hw (by decide),
          fits_mono hfh20 (by simp only [List.length_cons]; omega), fits_64 hw (by decide), fits_mono hfh20 (by omega)⟩)
      (fun c _ ⟨hA, hs3, hs7, hs15, hxA, hxS⟩ _ => by
        have hm : (execs preZ c).data.mem = Function.update (Function.update c.data.mem (hp + 2) (S + 1)) (hp + 15) srks.length := by
          det_simp [preZ, stScr, ldScr, hA.2.2.1, hs15, hxS, List.length_cons, Nat.add_sub_cancel, show hp + 15 ≠ hp + 2 by omega]
        exact ⟨appendSt17_of_scr_keep hA (by rfl) (fun z hz => by rw [hm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]),
          by rw [hm, Function.update_of_ne (by omega), Function.update_self],
          by rw [hm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hs3,
          by rw [hm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hs7,
          by rw [hm, Function.update_self], by det_simp [preZ, stScr, ldScr, hxA]⟩) le_rfl⟩
  have dT17 := recLiftQ (emitBool17_det (spec := spec) (M := M) (oZ + 13) true (by simpa using hbT17) fp hp m1 q0 out hw
      (fits_mono hfh_out (by omega)) (fits_mono hfh_out (by omega))) (Pre' := M1) (Post := M2)
    (fun _ h => h.1) (fun _ _ ⟨_, hs2, hs3, hs7, hs15, hxA⟩ ⟨hA', hm', hrs'⟩ =>
      ⟨hA', (hm' _ (by omega)).trans hs2, (hm' _ (by omega)).trans hs3, (hm' _ (by omega)).trans hs7,
       (hm' _ (by omega)).trans hs15, (hrs' xA (by decide) (by decide)).trans hxA⟩)
  have dLdSrk : ∃ g, DetB (spec := spec) w M p (oZ + 30) 12 M2 g (fun _ c => M3 c) 12 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oZ + 30) hbLdSrk).mono'
      (fun _ ⟨hA, _, _, hs7, _, _⟩ => by
        det_simp [ldSrk, ldScr, stScr, hA.2.2.1, hs7]
        exact ⟨fits_64 hw (by decide), fits_mono hfh20 (by omega), fits_64 hw (by decide), fits_mono hfh20 (by omega),
          fits_64 hw (by decide), fits_mono hfh20 (by omega), fits_64 hw (by decide), fits_mono hfh20 (by omega)⟩)
      (fun c2 _ ⟨hA, hs2, hs3, hs7, hs15, hxA⟩ _ => by
        have hmq1 : c2.data.mem (q + 1) = m1 (q + 1) := hA.2.2.2.2.2.2.2.2.1 (q + 1) (by omega)
        have hmq2 : c2.data.mem (q + 2) = m1 (q + 2) := hA.2.2.2.2.2.2.2.2.1 (q + 2) hq2_lt
        have hm : (execs ldSrk c2).data.mem = Function.update c2.data.mem (hp + 7) (m1 (q + 2)) := by
          det_simp [ldSrk, ldScr, stScr, hA.2.2.1, hs7, hmq2]
        exact ⟨appendSt17_of_scr_keep hA (by rfl) (fun z hz => by rw [hm, Function.update_of_ne (by omega)]),
          by rw [hm, Function.update_of_ne (by omega)]; exact hs2, by rw [hm, Function.update_of_ne (by omega)]; exact hs3,
          by rw [hm, Function.update_self], by rw [hm, Function.update_of_ne (by omega)]; exact hs15,
          by det_simp [ldSrk, ldScr, stScr, hxA], by det_simp [ldSrk, ldScr, stScr, hA.2.2.1, hs7, hmq1]⟩) le_rfl⟩
  have dCp := recLiftQ (copyRaw256_det (spec := spec) (M := M) (oZ + 42) hbCp256 fp hp a (m1 (q + 1)) (BitCodec.encode srk) out1 m1 q0 hw hsrk_len
      (fun i hi => hsl_srk.2.1 i (by rw [hsrk_len]; exact hi)) (fun i hi => hsl_srk.2.2 i (by rw [hsrk_len]; exact hi))
      (by simpa [hsrk_len] using hsl_srk.1) (fits_mono hfh_out (by omega)) (fits_mono hfh_out (by omega)))
    (Pre' := M3) (Post := M4) (fun _ ⟨hA, _, _, _, _, hxA, hxS⟩ => ⟨hA, hxA, hxS⟩)
    (fun _ _ ⟨_, hs2, hs3, hs7, hs15, _, _⟩ ⟨hA', hscr', hxA', _⟩ =>
      ⟨hA', (hscr' 2 (by decide)).trans hs2, (hscr' 3 (by decide)).trans hs3,
       (hscr' 7 (by decide)).trans hs7, (hscr' 15 (by decide)).trans hs15, hxA'⟩)
  have dLd2 : ∃ g, DetB (spec := spec) w M p (oZ + 100) 3 M4 g
      (fun _ c' => AppendSt17 w fp hp m1 q0 (out ++ ([true] ++ BitCodec.encode srk)) c' ∧
        c'.data.mem (hp + 3) = 0 ∧ c'.data.mem (hp + 7) = m1 (q + 2) ∧ c'.data.mem (hp + 15) = srks.length ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S + 1) 3 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (oZ + 100) hbLd2).mono'
      (fun _ ⟨hA, _⟩ => by det_simp [ldScr, hA.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hfh20 (by omega)⟩)
      (fun _ _ ⟨hA, hs2, hs3, hs7, hs15, hxA⟩ _ =>
        ⟨by simpa only [out2, out1, List.append_assoc] using appendSt17_regOnly hA (by rfl), hs3, hs7, hs15,
         by det_simp [ldScr, hxA], by det_simp [ldScr, hA.2.2.1, hs2]⟩) le_rfl⟩
  exact detSeqEx (detSeqEx (detSeqEx (detSeqEx dPre dT17 rfl rfl le_rfl) dLdSrk rfl rfl le_rfl) dCp rfl rfl le_rfl) dLd2 rfl rfl (by omega)

/-- Shared `copyNatCode (oB + 113) ++ zipProbeCode` tail (`204` instrs) for `stageCLoop_{zip_,}det`. -/
private theorem stageCLoopTail_det (oB : Nat)
    (hb : BlockAt p (oB + 113) (copyNatCode (oB + 113) ++ zipProbeCode))
    (fp hp a S q n remRcs : Nat) (ces : List Nat) (out : List Bool) (m1 : Nat → Nat) (q0 : Nat)
    (hw : 64 ≤ w) (hfh20 : Fits w (hp + 20))
    (hsl_n : SliceAt w m1 a hp S (BitCodec.encode n))
    (hsl_ces : SliceAt w m1 a hp (S + (BitCodec.encode n).length) (BitCodec.encode ces))
    (hf_n1 : Fits w (out.length + (BitCodec.encode n).length))
    (hf_n2 : Fits w (hp + 17 + (out.length + (BitCodec.encode n).length) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p (oB + 113) 204
      (fun c => AppendSt17 w fp hp m1 q0 out c ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 7) = q ∧
        c.data.mem (hp + 15) = remRcs ∧ c.data.regs xA = a ∧ c.data.regs xS = S) g
      (fun _ c' => AppendSt17 w fp hp m1 q0 (out ++ BitCodec.encode n) c' ∧ c'.data.mem (hp + 3) = 0 ∧
        c'.data.mem (hp + 7) = q ∧ c'.data.mem (hp + 15) = remRcs ∧ c'.data.regs xA = a ∧
        c'.data.regs xS = S + (BitCodec.encode n).length ∧
        c'.data.regs u3 = (if 0 < remRcs && !ces.isEmpty then 1 else 0) ∧ c'.data.regs u4 = 0)
      (54 * ((natToBits n).length / 16) + 827) := by
  obtain ⟨hbCN, hbZP⟩ := blkSplit (oB := oB + 300) hb (by simp)
  let M1 (c : RAMCfg numRegs) : Prop := AppendSt17 w fp hp m1 q0 (out ++ BitCodec.encode n) c ∧
    c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 7) = q ∧ c.data.mem (hp + 15) = remRcs ∧
    c.data.regs xA = a ∧ c.data.regs xS = S + (BitCodec.encode n).length
  have dCN := recLiftQ (copyNat_det (spec := spec) (M := M) (oB + 113) hbCN fp hp a S n out m1 q0 hw hsl_n.2.1 hsl_n.2.2 hsl_n.1 hf_n1 hf_n2)
    (Pre' := fun c => AppendSt17 w fp hp m1 q0 out c ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 7) = q ∧
      c.data.mem (hp + 15) = remRcs ∧ c.data.regs xA = a ∧ c.data.regs xS = S) (Post := M1)
    (fun _ ⟨hA, _, _, _, hxA, hxS⟩ => ⟨hA, hxA, hxS⟩)
    (fun _ _ ⟨_, hs3, hs7, hs15, _, _⟩ ⟨hA', hscr', hxA', hxS'⟩ =>
      ⟨hA', (hscr' 3 (by decide)).trans hs3, (hscr' 7 (by decide)).trans hs7, (hscr' 15 (by decide)).trans hs15, hxA', hxS'⟩)
  have dZP := recLiftQ (zipProbe_det (spec := spec) (M := M) (oB + 300) hbZP fp hp a (S + (BitCodec.encode n).length) remRcs ces (out ++ BitCodec.encode n) m1 q0 hw hfh20 hsl_ces)
    (Pre' := M1) (Post := fun c' => AppendSt17 w fp hp m1 q0 (out ++ BitCodec.encode n) c' ∧ c'.data.mem (hp + 3) = 0 ∧
      c'.data.mem (hp + 7) = q ∧ c'.data.mem (hp + 15) = remRcs ∧ c'.data.regs xA = a ∧
      c'.data.regs xS = S + (BitCodec.encode n).length ∧
      c'.data.regs u3 = (if 0 < remRcs && !ces.isEmpty then 1 else 0) ∧ c'.data.regs u4 = 0)
    (fun _ ⟨hA, _, _, hs15, hxA, hxS⟩ => ⟨hA, hs15, hxA, hxS⟩)
    (fun _ _ ⟨_, hs3, hs7, hs15, _, _⟩ ⟨hA', hm', hxA', hxS', hu3', hu4'⟩ =>
      ⟨hA', (congrFun hm' _).trans hs3, (congrFun hm' _).trans hs7, (congrFun hm' _).trans hs15, hxA', hxS', hu3', hu4'⟩)
  exact detSeqEx dCN dZP rfl rfl (by omega)

/-- Shared `ldScr 3 u1 ++ [.const u4 1]` (`4` instrs) preserving `AppendSt17`. -/
private theorem appLdScr3_det (o : Nat) (hb : BlockAt p o (ldScr 3 u1 ++ [.const u4 1]))
    (fp hp a S q s3 remRcs : Nat) (out : List Bool) (m1 : Nat → Nat) (q0 : Nat)
    (hw : 64 ≤ w) (hfh20 : Fits w (hp + 20)) :
    ∃ g, DetB (spec := spec) w M p o 4
      (fun c => AppendSt17 w fp hp m1 q0 out c ∧ c.data.mem (hp + 3) = s3 ∧ c.data.mem (hp + 7) = q ∧
        c.data.mem (hp + 15) = remRcs ∧ c.data.regs xA = a ∧ c.data.regs xS = S) g
      (fun _ c' => AppendSt17 w fp hp m1 q0 out c' ∧ c'.data.mem (hp + 3) = s3 ∧ c'.data.mem (hp + 7) = q ∧
        c'.data.mem (hp + 15) = remRcs ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S ∧
        c'.data.regs u1 = s3 ∧ c'.data.regs u4 = 1) 4 :=
  ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb).mono'
    (fun _ ⟨hA, _⟩ => by det_simp [ldScr, hA.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hfh20 (by omega), fits_64 hw (by decide)⟩)
    (fun _ _ ⟨hA, hs3, hs7, hs15, hxA, hxS⟩ _ =>
      ⟨appendSt17_regOnly hA (by rfl), hs3, hs7, hs15, by det_simp [ldScr, hxA], by det_simp [ldScr, hxS],
       by det_simp [ldScr, hA.2.2.1, hs3], rfl⟩) le_rfl⟩

/-- `stageCLoop` spec for `s3 = 0` over zipped `(srks, ces)` (`319` instrs). -/
private theorem stageCLoop_zip_det (oL : Nat) (hb : BlockAt p oL (stageCLoop oL))
    (fp hp a : Nat) (m1 : Nat → Nat) (q0 : Nat) (hw : 64 ≤ w) :
    ∀ (srks : List PublicKey) (ces : List Nat) (q S : Nat) (out : List Bool),
      srks.length ≤ hp →
      SrkTableAt w m1 a hp q srks →
      SliceAt w m1 a hp S (BitCodec.encode ces) →
      Fits w (hp + 20 +
        (out.length + ((srks.zip ces).flatMap fun p =>
          true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length)) →
      let zipBits := (srks.zip ces).flatMap fun p =>
        true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)
      ∃ g, DetB (spec := spec) w M p oL 319
        (fun c => AppendSt17 w fp hp m1 q0 out c ∧
          c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 7) = q ∧
          c.data.mem (hp + 15) = srks.length ∧
          c.data.regs xA = a ∧ c.data.regs xS = S ∧
          c.data.regs u3 = (if 0 < srks.length && !ces.isEmpty then 1 else 0) ∧
          c.data.regs u4 = 0)
        g
        (fun _ c' => AppendSt17 w fp hp m1 q0 (out ++ zipBits) c')
        (864 * ((srks.zip ces).map fun p => 3 + bits p.2 / 256).sum + 1)
  | [], _, _, _, out, _, _, _, _ | _ :: _, [], _, _, out, _, _, _, _ => by
    obtain ⟨hbr, _, _⟩ := loop_parts 317 hb
    exact detMonoEx (det_loop_done (.eq u3 u4) (fun c => AppendSt17 w fp hp m1 q0 out c ∧ c.data.regs u3 = 0 ∧ c.data.regs u4 = 0)
        hbr (fun _ _ ⟨hA, h⟩ => ⟨appendSt17_goto _ hA, h⟩) (fun _ _ ⟨_, hu3, hu4⟩ => by simp [condHolds, hu3, hu4]))
      (fun _ ⟨hA, _, _, _, _, _, hu3, hu4⟩ => ⟨hA, by simpa using hu3, hu4⟩) (fun _ _ _ ⟨hA, _⟩ => by simpa using hA) (by simp)
  | srk :: srks, ce :: ces, q, S, out, hsrks_le, hsrk, hsl_ces, hfh_all => by
    obtain ⟨hbr, hbB_raw, hj⟩ := loop_parts 317 hb
    let oB := oL + 1; let zero3 : List (RAMInstr numRegs) := [.const u1 0] ++ stScr 3 u1
    obtain ⟨hbLd0, hbs1⟩ := blkSplit (oB := oB + 4)
      (by have hB : BlockAt p oB (stageCLoopBody oB) := hbB_raw; unfold stageCLoopBody at hB
          simpa only [zero3, List.append_assoc] using hB :
        BlockAt p oB ((ldScr 3 u1 ++ [.const u4 1]) ++ (iteCode (.eq u1 u4) (zipSrkStep (oB + 5)) zero3 (oB + 4) ++
          (copyNatCode (oB + 113) ++ zipProbeCode)))) (by simp)
    obtain ⟨hbI, hbTail⟩ := blkSplit (oB := oB + 113) hbs1 (by simp [zero3])
    rw [encode_list_cons] at hsl_ces
    have hsl_ce_rest : SliceAt w m1 a hp (S + 1) (BitCodec.encode ce ++ BitCodec.encode ces) := by simpa [List.length_singleton] using hsl_ces.right
    have hfS1 : Fits w (S + 1) := fits_mono hsl_ce_rest.1 (by omega)
    let stepBits := true :: (BitCodec.encode srk ++ BitCodec.encode ce)
    let restBits := (srks.zip ces).flatMap fun x => true :: (BitCodec.encode x.1 ++ BitCodec.encode x.2)
    have hstep_len : stepBits.length = 257 + (BitCodec.encode ce).length := by simp [stepBits, encode_pk_len]; omega
    have hall_len : ((srk :: srks).zip (ce :: ces)).flatMap (fun x => true :: (BitCodec.encode x.1 ++ BitCodec.encode x.2)) = stepBits ++ restBits := rfl
    rw [hall_len, List.length_append] at hfh_all
    have hfh20 : Fits w (hp + 20) := fits_mono hfh_all (by omega)
    let outSrk := out ++ ([true] ++ BitCodec.encode srk)
    have houtSrk_len : outSrk.length = out.length + 257 := by simp [outSrk, encode_pk_len]
    have hf_cn_div : (outSrk.length + (BitCodec.encode ce).length) / w ≤ outSrk.length + (BitCodec.encode ce).length := Nat.div_le_self _ _
    have houtStep_eq : outSrk ++ BitCodec.encode ce = out ++ stepBits := by simp [outSrk, stepBits, List.append_assoc]
    have dLd0 := appLdScr3_det (spec := spec) (M := M) oB hbLd0 fp hp a S q 0 (srk :: srks).length out m1 q0 hw hfh20
    have dI := recIteF
      (Pre := fun c => AppendSt17 w fp hp m1 q0 out c ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 7) = q ∧
        c.data.mem (hp + 15) = (srk :: srks).length ∧ c.data.regs xA = a ∧ c.data.regs xS = S ∧
        c.data.regs u1 = 0 ∧ c.data.regs u4 = 1)
      (L := 109) (tE := 525) (tB := 527) hbI (fun _ _ ⟨_, _, _, _, _, _, hu1, hu4⟩ => by simp [condHolds, hu1, hu4])
      (fun hbE => zipSrkStep_det (spec := spec) (M := M) (oB + 5) hbE fp hp a q S srk srks out m1 q0 hw hfS1 hsrks_le (fits_mono hfh_all (by rw [hstep_len]; omega)) hsrk)
      (fun _ _ ⟨hA, hs3, hs7, hs15, hxA, hxS, _, _⟩ => ⟨appendSt17_goto _ hA, hs3, hs7, hs15, hxA, hxS⟩)
      (fun _ _ ⟨hA, hr⟩ => ⟨appendSt17_goto _ hA, hr⟩) rfl (by simp [zero3]) le_rfl
    have dTail := stageCLoopTail_det (spec := spec) (M := M) oB hbTail fp hp a (S + 1) (m1 (q + 2)) ce srks.length ces outSrk m1 q0 hw hfh20
      hsl_ce_rest.left hsl_ce_rest.right (fits_mono hfh_all (by rw [houtSrk_len, hstep_len]; omega))
      (fits_mono hfh_all (by rw [houtSrk_len] at hf_cn_div; rw [houtSrk_len, hstep_len]; omega))
    obtain ⟨gB, hgB⟩ := detMonoEx
      (Pre' := fun c => AppendSt17 w fp hp m1 q0 out c ∧ c.data.mem (hp + 3) = 0 ∧ c.data.mem (hp + 7) = q ∧
        c.data.mem (hp + 15) = (srk :: srks).length ∧ c.data.regs xA = a ∧ c.data.regs xS = S ∧
        c.data.regs u3 = 1 ∧ c.data.regs u4 = 0)
      (detSeqEx (detSeqEx dLd0 dI rfl rfl le_rfl) dTail rfl rfl le_rfl)
      (fun _ ⟨hA, hs3, hs7, hs15, hxA, hxS, _, _⟩ => ⟨hA, hs3, hs7, hs15, hxA, hxS⟩)
      (fun _ _ _ h => houtStep_eq ▸ h) le_rfl
    obtain ⟨gRest, hgRest⟩ := stageCLoop_zip_det oL hb fp hp a m1 q0 hw srks ces (m1 (q + 2)) (S + 1 + (BitCodec.encode ce).length)
      (out ++ stepBits) (by simp only [List.length_cons] at hsrks_le; omega) hsrk.2.2 hsl_ce_rest.right
      (by simpa only [List.length_append, Nat.add_assoc] using hfh_all)
    have hnb_ce := natToBits_length_le ce
    exact detMonoEx (det_loop_step (.eq u3 u4) _ _ (fun c' => AppendSt17 w fp hp m1 q0 ((out ++ stepBits) ++ restBits) c') hbr hj
        (fun _ _ ⟨hA, hr⟩ => ⟨appendSt17_goto _ hA, hr⟩) (fun _ _ ⟨hA, hr⟩ => ⟨appendSt17_goto _ hA, hr⟩)
        (fun _ _ ⟨_, _, _, _, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4]) hgB hgRest)
      (fun _ ⟨hA, hs3, hs7, hs15, hxA, hxS, hu3, hu4⟩ => ⟨hA, hs3, hs7, hs15, hxA, hxS, by simpa using hu3, hu4⟩)
      (fun _ _ _ hA' => by simpa only [hall_len, List.append_assoc] using hA')
      (by simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]; omega)

/-- Full `stageCLoop` spec (`319` instrs): step 0 (`s3 = 1`) copies `BitCodec.encode epoch`, then
`stageCLoop_zip_det` copies lockstep `(srk, ce)` pairs. -/
private theorem stageCLoop_det (oL : Nat) (hb : BlockAt p oL (stageCLoop oL))
    (fp hp a q S_ep epoch : Nat) (srks : List PublicKey) (ces : List Nat) (out : List Bool)
    (m1 : Nat → Nat) (q0 : Nat) (hw : 64 ≤ w)
    (hsrks_le : srks.length ≤ hp)
    (hsrk : SrkTableAt w m1 a hp q srks)
    (hsl : SliceAt w m1 a hp S_ep (BitCodec.encode epoch ++ BitCodec.encode ces))
    (hfh_all : Fits w (hp + 20 +
      (out.length + (BitCodec.encode epoch).length +
        ((srks.zip ces).flatMap fun p =>
          true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length))) :
    let zipBits := (srks.zip ces).flatMap fun p =>
      true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)
    ∃ g, DetB (spec := spec) w M p oL 319
      (fun c => AppendSt17 w fp hp m1 q0 out c ∧
        c.data.mem (hp + 3) = 1 ∧ c.data.mem (hp + 7) = q ∧
        c.data.mem (hp + 15) = srks.length ∧
        c.data.regs xA = a ∧ c.data.regs xS = S_ep ∧
        c.data.regs u3 = 1 ∧ c.data.regs u4 = 0)
      g
      (fun _ c' => AppendSt17 w fp hp m1 q0 (out ++ BitCodec.encode epoch ++ zipBits) c')
      (54 * ((natToBits epoch).length / 16) + 840 +
        864 * ((srks.zip ces).map fun p => 3 + bits p.2 / 256).sum) := by
  obtain ⟨hbr, hbB_raw, hj⟩ := loop_parts 317 hb
  let oB := oL + 1; let zero3 : List (RAMInstr numRegs) := [.const u1 0] ++ stScr 3 u1
  obtain ⟨hbLd0, hbs1⟩ := blkSplit (oB := oB + 4)
    (by have hB : BlockAt p oB (stageCLoopBody oB) := hbB_raw; unfold stageCLoopBody at hB
        simpa only [zero3, List.append_assoc] using hB :
      BlockAt p oB ((ldScr 3 u1 ++ [.const u4 1]) ++ (iteCode (.eq u1 u4) (zipSrkStep (oB + 5)) zero3 (oB + 4) ++
        (copyNatCode (oB + 113) ++ zipProbeCode)))) (by simp)
  obtain ⟨hbI, hbTail⟩ := blkSplit (oB := oB + 113) hbs1 (by simp [zero3])
  have hfh20 : Fits w (hp + 20) := fits_mono hfh_all (by omega)
  have hf_ep_div : (out.length + (BitCodec.encode epoch).length) / w ≤ out.length + (BitCodec.encode epoch).length := Nat.div_le_self _ _
  have dLd0 := appLdScr3_det (spec := spec) (M := M) oB hbLd0 fp hp a S_ep q 1 srks.length out m1 q0 hw hfh20
  have dI := recIteT
    (Pre := fun c => AppendSt17 w fp hp m1 q0 out c ∧ c.data.mem (hp + 3) = 1 ∧ c.data.mem (hp + 7) = q ∧
      c.data.mem (hp + 15) = srks.length ∧ c.data.regs xA = a ∧ c.data.regs xS = S_ep ∧
      c.data.regs u1 = 1 ∧ c.data.regs u4 = 1)
    (PreT := fun c => AppendSt17 w fp hp m1 q0 out c ∧ c.data.mem (hp + 7) = q ∧
      c.data.mem (hp + 15) = srks.length ∧ c.data.regs xA = a ∧ c.data.regs xS = S_ep)
    (Post := fun c' => AppendSt17 w fp hp m1 q0 out c' ∧ c'.data.mem (hp + 3) = 0 ∧ c'.data.mem (hp + 7) = q ∧
      c'.data.mem (hp + 15) = srks.length ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S_ep)
    (L := 109) (ot := oB + 109) (lt := 4) (tT := 4) (tB := 6) hbI
    (fun _ _ ⟨_, _, _, _, _, _, hu1, hu4⟩ => by simp [condHolds, hu1, hu4])
    (fun hbZ => ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) zero3 (oB + 109) hbZ).mono'
      (fun _ ⟨hA, _⟩ => by det_simp [zero3, stScr, hA.2.2.1]; exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_mono hfh20 (by omega)⟩)
      (fun c1 _ ⟨hA, hs7, hs15, hxA, hxS⟩ _ => by
        have hm : (execs zero3 c1).data.mem = Function.update c1.data.mem (hp + 3) 0 := by det_simp [zero3, stScr, hA.2.2.1]
        exact ⟨appendSt17_of_scr_keep hA (by rfl) (fun z hz => by rw [hm, Function.update_of_ne (by omega)]),
          by rw [hm, Function.update_self], by rw [hm, Function.update_of_ne (by omega)]; exact hs7,
          by rw [hm, Function.update_of_ne (by omega)]; exact hs15, by det_simp [zero3, stScr, hxA], by det_simp [zero3, stScr, hxS]⟩) le_rfl⟩)
    (fun _ _ ⟨hA, _, hs7, hs15, hxA, hxS, _, _⟩ => ⟨appendSt17_goto _ hA, hs7, hs15, hxA, hxS⟩)
    (by simp) (by simp [zero3]) (by simp [zero3]) le_rfl
  have dTail := stageCLoopTail_det (spec := spec) (M := M) oB hbTail fp hp a S_ep q epoch srks.length ces out m1 q0 hw hfh20
    hsl.left hsl.right (fits_mono hfh_all (by omega)) (fits_mono hfh_all (by omega))
  obtain ⟨gB, hgB⟩ := detMonoEx
    (Pre' := fun c => AppendSt17 w fp hp m1 q0 out c ∧ c.data.mem (hp + 3) = 1 ∧ c.data.mem (hp + 7) = q ∧
      c.data.mem (hp + 15) = srks.length ∧ c.data.regs xA = a ∧ c.data.regs xS = S_ep ∧
      c.data.regs u3 = 1 ∧ c.data.regs u4 = 0)
    (detSeqEx (detSeqEx dLd0 dI rfl rfl le_rfl) dTail rfl rfl le_rfl)
    (fun _ ⟨hA, hs3, hs7, hs15, hxA, hxS, _, _⟩ => ⟨hA, hs3, hs7, hs15, hxA, hxS⟩) (fun _ _ _ h => h) le_rfl
  obtain ⟨gZ, hgZ⟩ := stageCLoop_zip_det (spec := spec) (M := M) oL hb fp hp a m1 q0 hw srks ces q (S_ep + (BitCodec.encode epoch).length)
    (out ++ BitCodec.encode epoch) hsrks_le hsrk hsl.right (by simpa only [List.length_append, Nat.add_assoc] using hfh_all)
  exact detMonoEx (det_loop_step (.eq u3 u4) _ _ _ hbr hj
      (fun _ _ ⟨hA, hr⟩ => ⟨appendSt17_goto _ hA, hr⟩) (fun _ _ ⟨hA, hr⟩ => ⟨appendSt17_goto _ hA, hr⟩)
      (fun _ _ ⟨_, _, _, _, _, _, hu3, hu4⟩ => by simp [condHolds, hu3, hu4]) hgB hgZ)
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Complete Stage (c) spec (`375` instrs, `≤ 864 * binStIo out` steps). -/
theorem stageC_det {ℓ : Nat} {Pt : Type} (dst o : Nat) (hb : BlockAt p o (stageCCode dst o))
    (fp hp0 hb0 q0 a_g S_ep : Nat) (m1 : Nat → Nat)
    (regIdA regIdB bobRemoteRegId : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (g : GhostState Bytes)
    (hw : 64 ≤ w) (hfp_dst : fp + dst < hp0) (hhb : hb0 ≤ hp0)
    (hsrk : SrkTableAt w m1 a_g (hp0 + 16 + tblSize g.session.receiverChains)
      (hp0 + 16) (g.session.receiverChains.map (·.senderRatchetKey)))
    (hsl_ep : SliceAt w m1 a_g (hp0 + 16 + tblSize g.session.receiverChains) S_ep
      (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs))
    (hfhC : Fits w ((hp0 + 16 + tblSize g.session.receiverChains) + 20 +
      (BitCodec.encode (e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g))).length)) :
    let hp1 := hp0 + 16 + tblSize g.session.receiverChains
    let wireBytes := encodeRecordUnderExtras
      (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g
    let out := e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)
    let bs_out := BitCodec.encode out
    ∃ gC, DetB (spec := spec) w M p o 375
      (fun c => RecOutSt w fp hp1 m1 q0 (partyToBool g.party) wireBytes c ∧
        c.data.mem (hp1 + 7) = hp0 + 16 ∧
        c.data.mem (hp1 + 15) = g.session.receiverChains.length ∧
        c.data.regs xA = a_g ∧ c.data.regs xS = S_ep)
      gC
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp1 + 17 + wordsFor w bs_out.length ∧
        (∀ x, x < hp1 → x ≠ fp + dst → c'.data.mem x = m1 x) ∧
        0 < hp1 + 16 ∧ Fits w bs_out.length ∧
        BlobAt w c'.data.mem hb0 (c'.data.regs regHp) (hp1 + 16) bs_out ∧
        c'.data.mem (fp + dst) = hp1 + 16)
      (864 * binStIo out) := by
  let hp1 := hp0 + 16 + tblSize g.session.receiverChains
  let wireBytes := encodeRecordUnderExtras (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g
  let out := e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)
  let bs_out := BitCodec.encode out
  change Fits w (hp1 + 20 + bs_out.length) at hfhC
  let srks := g.session.receiverChains.map (·.senderRatchetKey)
  let zipBits := (srks.zip g.chainEpochs).flatMap fun p => true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)
  let out0 := partyToBool g.party :: fl (wireBytes.take recCapBytes)
  let out1 := out0 ++ [false]; let out2 := out1 ++ BitCodec.encode g.epoch ++ zipBits; let out3 := out2 ++ [false]
  have hbs_eq : out3 = bs_out := by
    rw [show bs_out = _ from encode_e2eEncodeSessionRecord_eq (ℓ := ℓ) (Pt := Pt) regIdA regIdB bobRemoteRegId hdr g]
    dsimp only [out3, out2, out1, out0, wireBytes, zipBits, srks]; simp only [List.append_assoc]
  have hbs_len : out3.length = bs_out.length := congrArg List.length hbs_eq
  have hout3_decomp : bs_out.length = out1.length + (BitCodec.encode g.epoch).length + zipBits.length + 1 := by
    rw [← hbs_len]; simp only [out3, out2, List.length_append, List.length_singleton]
  have hout1_len : out1.length = out0.length + 1 := by simp [out1]
  have hsrks_le : srks.length ≤ hp1 := by have := rcs_length_le_tblSize g.session.receiverChains; simp only [srks, List.length_map, hp1]; omega
  let initC : List (RAMInstr numRegs) := [.const u1 1] ++ stScr 3 u1 ++ [.const u3 1, .const u4 0]
  obtain ⟨hbF1, hbs1⟩ := blkSplit (oB := o + 17)
    (by unfold stageCCode at hb; simpa only [initC, List.append_assoc] using hb :
      BlockAt p o (emitFalse17Code ++ (initC ++ (stageCLoop (o + 23) ++ (emitFalse17Code ++ append17FinCode dst))))) (by simp)
  obtain ⟨hbInit, hbs2⟩ := blkSplit (oB := o + 23) hbs1 (by simp [initC])
  obtain ⟨hbLoop, hbs3⟩ := blkSplit (oB := o + 342) hbs2 (by simp)
  obtain ⟨hbF2, hbFin⟩ := blkSplit (oB := o + 359) hbs3 (by simp)
  have hfh20 : Fits w (hp1 + 20) := fits_mono hfhC (by omega)
  have hf_div0 : out0.length / w ≤ out0.length := Nat.div_le_self _ _
  have hf_div2 : out2.length / w ≤ out2.length := Nat.div_le_self _ _
  have hout2_len : out2.length + 1 = bs_out.length := by rw [← hbs_len]; simp [out3]
  have hbs_pos : 1 ≤ bs_out.length := by rw [← hout2_len]; omega
  have hf_fin_div : (bs_out.length - 1) / w ≤ bs_out.length - 1 := Nat.div_le_self _ _
  let M1 (c : RAMCfg numRegs) : Prop := AppendSt17 w fp hp1 m1 q0 out1 c ∧ c.data.mem (hp1 + 7) = hp0 + 16 ∧
    c.data.mem (hp1 + 15) = srks.length ∧ c.data.regs xA = a_g ∧ c.data.regs xS = S_ep
  let M2 (c : RAMCfg numRegs) : Prop := AppendSt17 w fp hp1 m1 q0 out1 c ∧ c.data.mem (hp1 + 3) = 1 ∧
    c.data.mem (hp1 + 7) = hp0 + 16 ∧ c.data.mem (hp1 + 15) = srks.length ∧
    c.data.regs xA = a_g ∧ c.data.regs xS = S_ep ∧ c.data.regs u3 = 1 ∧ c.data.regs u4 = 0
  have dF1 := recLiftQ (emitBool17_det (spec := spec) (M := M) o false (by simpa using hbF1) fp hp1 m1 q0 out0 hw
      (fits_mono hfhC (by omega)) (fits_mono hfhC (by omega)))
    (Pre' := fun c => RecOutSt w fp hp1 m1 q0 (partyToBool g.party) wireBytes c ∧ c.data.mem (hp1 + 7) = hp0 + 16 ∧
      c.data.mem (hp1 + 15) = g.session.receiverChains.length ∧ c.data.regs xA = a_g ∧ c.data.regs xS = S_ep) (Post := M1)
    (fun _ h => h.1.1) (fun _ _ ⟨_, hs7, hs15, hxA, hxS⟩ ⟨hA', hm', hrs'⟩ =>
      ⟨hA', (hm' _ (by omega)).trans hs7, (hm' _ (by omega)).trans (hs15.trans (List.length_map _).symm),
       (hrs' xA (by decide) (by decide)).trans hxA, (hrs' xS (by decide) (by decide)).trans hxS⟩)
  have dInit : ∃ g, DetB (spec := spec) w M p (o + 17) 6 M1 g (fun _ c => M2 c) 6 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) initC (o + 17) hbInit).mono'
      (fun _ ⟨hA, _⟩ => by det_simp [initC, stScr, hA.2.2.1]; exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_mono hfh20 (by omega), fits_64 hw (by decide), fits_64 hw (by decide)⟩)
      (fun c1 _ ⟨hA, hs7, hs15, hxA, hxS⟩ _ => by
        have hm : (execs initC c1).data.mem = Function.update c1.data.mem (hp1 + 3) 1 := by det_simp [initC, stScr, hA.2.2.1]
        exact ⟨appendSt17_of_scr_keep hA (by rfl) (fun z hz => by rw [hm, Function.update_of_ne (by omega)]),
          by rw [hm, Function.update_self], by rw [hm, Function.update_of_ne (by omega)]; exact hs7,
          by rw [hm, Function.update_of_ne (by omega)]; exact hs15, by det_simp [initC, stScr, hxA],
          by det_simp [initC, stScr, hxS], by det_simp [initC, stScr], by det_simp [initC, stScr]⟩) le_rfl⟩
  have dLoop := stageCLoop_det (spec := spec) (M := M) (o + 23) hbLoop fp hp1 a_g (hp0 + 16) S_ep g.epoch srks g.chainEpochs out1 m1 q0 hw
    hsrks_le hsrk hsl_ep (fits_mono hfhC (by dsimp only [zipBits] at hout3_decomp; omega))
  have dF2 := recLiftQ (emitBool17_det (spec := spec) (M := M) (o + 342) false (by simpa using hbF2) fp hp1 m1 q0 out2 hw
      (fits_mono hfhC (by omega)) (fits_mono hfhC (by omega)))
    (Pre' := AppendSt17 w fp hp1 m1 q0 out2) (Post := AppendSt17 w fp hp1 m1 q0 bs_out)
    (fun _ h => h) (fun _ _ _ ⟨hA', _⟩ => hbs_eq ▸ hA')
  have dFin := detLiftEx (append17Fin_det (spec := spec) (M := M) (o + 359) dst hbFin fp hp1 hb0 m1 q0 bs_out hw hbs_pos
      (fits_mono hfhC (by omega)) (fits_mono hfhC (by omega)) (by dsimp only [hp1]; omega) (by dsimp only [hp1]; omega)
      (fits_mono hfhC (by omega))) (Pre' := AppendSt17 w fp hp1 m1 q0 bs_out)
    (Post := fun c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp1 + 17 + wordsFor w bs_out.length ∧
      (∀ x, x < hp1 → x ≠ fp + dst → c'.data.mem x = m1 x) ∧ 0 < hp1 + 16 ∧ Fits w bs_out.length ∧
      BlobAt w c'.data.mem hb0 (c'.data.regs regHp) (hp1 + 16) bs_out ∧ c'.data.mem (fp + dst) = hp1 + 16)
    (fun _ h => h) (fun _ _ _ h => h)
  have hnb_ep := natToBits_length_le g.epoch
  have hbin_io : out.epochs.epoch = g.epoch ∧ out.epochs.chains = srks.zip g.chainEpochs := ⟨rfl, rfl⟩
  exact detSeqEx (detSeqEx (detSeqEx (detSeqEx dF1 dInit rfl rfl le_rfl) dLoop rfl rfl le_rfl) dF2 rfl rfl le_rfl) dFin rfl rfl
    (by unfold binStIo; rw [hbin_io.1, hbin_io.2]; dsimp only [srks]; omega)

/-- Combined Stage (b) + Stage (c) deterministic specification (`3036` instructions,
`≤ 29350000 + 775 * ghostStIo g + 864 * binStIo out` steps) from `StageBCPre` (matching
`Stage0APost` field-for-field). -/
theorem stageBC_det {ℓ : Nat} {Pt : Type} (dst o : Nat) (hb : BlockAt p o (stageBCCode dst o))
    (fp hp0 hb0 q0 pGhost pEk pKem : Nat) (m0 : Nat → Nat)
    (regIdA regIdB bobRemoteRegId : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (g : GhostState Bytes)
    (hw : 64 ≤ w) (hfp_dst : fp + dst < hp0) (hhb : hb0 ≤ hp0)
    (hbEk : BlobAt w m0 hb0 hp0 pEk (BitCodec.encode (ofU8 hdr.2.1)))
    (hfEk : Fits w (9 * (ofU8 hdr.2.1).length + 1))
    (hbKem : BlobAt w m0 hb0 hp0 pKem (BitCodec.encode (ofU8 hdr.2.2.2.2.2)))
    (hfKem : Fits w (9 * (ofU8 hdr.2.2.2.2.2).length + 1))
    (hbGhost : BlobAt w m0 hb0 hp0 pGhost (BitCodec.encode g))
    (hfGhost : Fits w (BitCodec.encode g).length)
    (hfhB : Fits w (hp0 + 16 + tblSize g.session.receiverChains + 108020))
    (hfhC : Fits w ((hp0 + 16 + tblSize g.session.receiverChains) + 20 +
      (BitCodec.encode (e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g))).length)) :
    let hp1 := hp0 + 16 + tblSize g.session.receiverChains
    let ek := ofU8 hdr.2.1
    let kem := ofU8 hdr.2.2.2.2.2
    let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
    let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
    let spkU := hdr.2.2.1.toNat
    let opkOpt := hdr.2.2.2.1.map UInt32.toNat
    let pqspkU := hdr.2.2.2.2.1.toNat
    let totLen := (sessWireBody regIdA.toNat regIdB.toNat bobRemoteRegId.toNat
      spkU pqspkU opkOpt ek32 kem1568 g).length
    let isB := partyToBool g.party
    let mode := if !g.session.pendingPreKey then 0 else if isB then 1 else 2
    let remReg := if isB then bobRemoteRegId.toNat else regIdB.toNat
    let locReg := if isB then regIdB.toNat else regIdA.toNat
    let remBits := match g.session.remoteIdentity with | none => 1 | some _ => 257
    let S_rcs := 1 + 288 + remBits + 288 + (BitCodec.encode g.session.senderChain).length
    let out := e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)
    let bs_out := BitCodec.encode out
    ∃ gBC, DetB (spec := spec) w M p o 3036
      (fun c => Nonempty (StageBCPre w fp hp0 hp1 m0 q0 (pGhost + 1) totLen isB pEk pKem mode
        remReg locReg spkU opkOpt pqspkU g.session.receiverChains S_rcs c))
      gBC
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = hp1 + 17 + wordsFor w bs_out.length ∧
        (∀ x, x < hp0 → x ≠ fp + dst → c'.data.mem x = m0 x) ∧
        0 < hp1 + 16 ∧ Fits w bs_out.length ∧
        BlobAt w c'.data.mem hb0 (c'.data.regs regHp) (hp1 + 16) bs_out ∧
        c'.data.mem (fp + dst) = hp1 + 16)
      (29350000 + 775 * ghostStIo g + 864 * binStIo out) := by
  have hw0 : 0 < w := by omega
  let hp1 := hp0 + 16 + tblSize g.session.receiverChains; let a_g := pGhost + 1
  let ek := ofU8 hdr.2.1; let kem := ofU8 hdr.2.2.2.2.2
  let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
  let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
  let spkU := hdr.2.2.1.toNat; let opkOpt := hdr.2.2.2.1.map UInt32.toNat; let pqspkU := hdr.2.2.2.2.1.toNat
  let totLen := (sessWireBody regIdA.toNat regIdB.toNat bobRemoteRegId.toNat spkU pqspkU opkOpt ek32 kem1568 g).length
  let isB := partyToBool g.party; let mode := if !g.session.pendingPreKey then 0 else if isB then 1 else 2
  let remReg := if isB then bobRemoteRegId.toNat else regIdB.toNat; let locReg := if isB then regIdB.toNat else regIdA.toNat
  let remBits := match g.session.remoteIdentity with | none => 1 | some _ => 257
  let S_rcs := 1 + 288 + remBits + 288 + (BitCodec.encode g.session.senderChain).length
  let S_ep := S_rcs + (BitCodec.encode g.session.receiverChains).length + 1 + 9 * g.session.pqRatchetState.length + 1
  let out := e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g); let bs_out := BitCodec.encode out
  change Fits w (hp1 + 20 + bs_out.length) at hfhC
  obtain ⟨hbB, hbC⟩ := blkSplit (oB := o + 2661) hb (by simp)
  have hsl0 : SliceAt w m0 a_g hp0 0 (BitCodec.encode g) := SliceAt.of_blob hw0 hbGhost hfGhost
  rw [encode_ghostState_eq] at hsl0; have hsl1 := hsl0.right; simp only [List.length_singleton, Nat.zero_add] at hsl1
  have hrem_enc : (BitCodec.encode g.session.remoteIdentity).length = remBits := by
    dsimp only [remBits]; cases g.session.remoteIdentity <;> simp [encode_opt_none, encode_opt_some, encode_idKey_len]
  have hsl_rcs_m0 : SliceAt w m0 a_g hp0 S_rcs
      (BitCodec.encode g.session.receiverChains ++ ([g.session.pendingPreKey] ++
        ((fl g.session.pqRatchetState ++ [false]) ++ (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs)))) := by
    simpa [S_rcs, encode_bv_length, encode_idKey_len, hrem_enc, Nat.add_assoc] using hsl1.right.right.right.right.right.right
  have hsl_ep_m0 : SliceAt w m0 a_g hp0 S_ep (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs) := by
    simpa [S_ep, List.length_append, fl_length, List.length_singleton, Nat.add_assoc] using hsl_rcs_m0.right.right.right
  let PreBC : RAMCfg numRegs → Prop := fun c => Nonempty (StageBCPre w fp hp0 hp1 m0 q0 a_g totLen isB pEk pKem mode
    remReg locReg spkU opkOpt pqspkU g.session.receiverChains S_rcs c)
  refine detParamWit (fun c => c.data.mem) fun mc ⟨cw, ⟨st0⟩, hmc0⟩ => ?_
  have h01 : hp0 ≤ hp1 := by dsimp only [hp1]; omega
  have hmc_eq : ∀ x, x < hp1 → mc x = st0.m1 x := fun x hx => hmc0.symm ▸ st0.hRec.1.2.2.2.2.2.2.2.2.1 x hx
  have hm0_mc : ∀ x, x < hp0 → mc x = m0 x := fun x hx => (hmc_eq x (by dsimp only [hp1]; omega)).trans (st0.hm0 x hx)
  have hRc_mc : RcTableAt mc (hp0 + 16) S_rcs g.session.receiverChains :=
    st0.hRcTbl.ext (hp0 + 16) S_rcs g.session.receiverChains (fun x _ hx2 => hmc_eq x (by dsimp only [hp1]; omega))
  have hsrk := srkTableAt_of_rcTableAt hm0_mc (hp0 + 16) S_rcs g.session.receiverChains _ (by dsimp only [hp1]; omega) h01 hRc_mc hsl_rcs_m0
  let Mid (c1 : RAMCfg numRegs) : Prop := RecOutSt w fp hp1 mc q0 isB
      (encodeRecordUnderExtras (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g) c1 ∧
    c1.data.mem (hp1 + 7) = hp0 + 16 ∧ c1.data.mem (hp1 + 15) = g.session.receiverChains.length ∧
    c1.data.regs xA = a_g ∧ c1.data.regs xS = S_ep
  have dB := recLiftQ (stageB_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) o hbB fp hp0 hb0 q0 pGhost pEk pKem mc regIdA regIdB bobRemoteRegId hdr g
      hw (by omega) hfhB (BlobAt.mono_ext hw0 hbEk hm0_mc h01) hfEk (BlobAt.mono_ext hw0 hbKem hm0_mc h01) hfKem
      (BlobAt.mono_ext hw0 hbGhost hm0_mc h01) hfGhost hRc_mc)
    (Pre' := fun c => PreBC c ∧ c.data.mem = mc) (Post := Mid)
    (fun c ⟨⟨st⟩, hmc⟩ => by
      obtain ⟨⟨hq, hFp, hHp, hW, hM, hB, hD, hP, _, hbits, hinv⟩, hrem⟩ := st.hRec
      exact ⟨⟨⟨hq, hFp, hHp, hW, hM, hB, hD, hP, fun x _ => congrFun hmc x, hbits, hinv⟩, hrem⟩,
        st.hxA, st.hxS, st.s1, st.s3, st.s4, st.s5, st.s6, st.s8, st.s9, st.s10, st.s11, st.s12, st.s13, st.s14⟩)
    (fun _ _ ⟨⟨st⟩, _⟩ ⟨hR', hK', hxA', hxS'⟩ =>
      ⟨hR', (hK' 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans st.s7,
       (hK' 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans st.s15, hxA', hxS'⟩)
  have dC := recLiftQ (stageC_det (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) dst (o + 2661) hbC fp hp0 hb0 q0 a_g S_ep mc regIdA regIdB bobRemoteRegId hdr g
      hw hfp_dst hhb hsrk ((hsl_ep_m0.ext_mem hm0_mc).mono_hp h01) hfhC)
    (Pre' := Mid) (Post := fun c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
      c'.data.regs regHp = hp1 + 17 + wordsFor w bs_out.length ∧ (∀ x, x < hp0 → x ≠ fp + dst → c'.data.mem x = m0 x) ∧
      0 < hp1 + 16 ∧ Fits w bs_out.length ∧ BlobAt w c'.data.mem hb0 (c'.data.regs regHp) (hp1 + 16) bs_out ∧
      c'.data.mem (fp + dst) = hp1 + 16)
    (fun _ h => h) (fun _ _ _ ⟨hq', hFp', hHp', hmem', hpos', hfbs', hblob', hdst'⟩ =>
      ⟨hq', hFp', hHp', fun x hx hne => (hmem' x (lt_of_lt_of_le hx h01) hne).trans (hm0_mc x hx), hpos', hfbs', hblob', hdst'⟩)
  exact detSeqEx dB dC rfl rfl (by omega)

end StageCSpecs

end Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageBC
