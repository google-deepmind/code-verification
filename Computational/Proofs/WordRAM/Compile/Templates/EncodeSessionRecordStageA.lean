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
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Stage 0 (prologue) and Stage (a) (wire-length & metadata table builder) for `encodeSessionRecord`

Untrusted. Implements `stage0ACode w dst o` (`1135` instructions, zero wide bits at `15 ≤ N`,
`w ≤ N`, `dst ≤ N`, `o + 1135 ≤ N`):

1. `det_loop_done` and `det_loop_step`: structural single-step loop combinators enabling direct
   list-induction loop proofs without index arithmetic.
2. `RecordLayout` and `RcTableAt.srk_slices`: heap layout of `.encodeSessionRecord` inputs and
   lockstep slice extraction for Stage (c)'s `senderRatchetKey` walk.
3. `prologueCode w dst o` (`187` instructions): extracts input tuple fields into scratch slots
   `hp0 + 1 .. hp0 + 15` and reads `partyToBool g.party`.
4. `stageACode w o` (`948` instructions): scans `BitCodec.encode g` in one pass, builds `RcTableAt`
   in `[hp0 + 16, hp1)` (`hp1 = hp0 + 16 + tblSize g.session.receiverChains`), computes exact
   `(sessWireBody ...).length` in slot `3`, copies scratch slots to `hp1 + 1 .. hp1 + 15`, and opens
   `RecOutSt w fp hp1 m1 q0 (partyToBool g.party) []`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageA

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords instBitCodecList)
open _root_.ReductionDsl (partyToBool ghostStIo)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some InR)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc condHolds spec_branch)
open Computational.Proofs.WordRAM.RamLib.Control (jumpAfter)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_straight det_seq det_loop
  det_vac det_ite_true det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one shift_mask_full
  shift_mask_full_lt shift_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 Keep fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_nil fl_length)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ProPre)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode ite_true_det
  ite_false_det fits_64 shl_32)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord (leb lebLen leb_lt128
  lebLen_step lebLen_u32 lebLen_u64 lebLen_mod64 sext32 sext32_lt u32Fld u32FldLen i32Fld
  i32FldLen lenFld bytesFld u32Fld_length i32Fld_length lenFld_length sRem recCapBytes
  AppendSt17 RecOutSt ldScr stScr constByte const32 const256 const768000 maskMod64XACode
  append17SetupCode emitField17Code rdKCode lebLenCode u32FldLenCode i32FldLenCode
  append17Setup_det emitField17_det rdK_det lebLen_det u32FldLen_det i32FldLen_det
  sp_wrCode sp_rdCode sp_lebLen)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordEmit (ldScr_det stScr_det
  constByte_det const768000_det maskMod64XA_det keyToBytes32_length)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan (SliceAt
  rdBit_of_slice rd32_of_slice encode_pk_len encode_idKey_len encode_privKey_len
  encode_ghostState_eq encode_opt_none encode_opt_some encode_senderChain_eq encode_chainKey_eq
  encode_receiverChain_eq encode_messageKey_eq encode_list_nil encode_list_cons
  mkWireBody rcWireBody MkTableAt tblSize RcTableAt sessWireBody rcWireBody_length_lt
  sessWireBody_length_lt rdBitCode scan1BytesCode mkBodyLenCode rdBit_det scan1Bytes_det
  mkBodyLen_det sp_rdBit)

open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
  (detLoopDone detLoopStep detParamEx' blkSplit blkSplitEq loopParts detSeqEx detLiftEx detMonoEx detParamWit
   NoStore AvoidRegs execs_noStore execs_avoidRegs execs_avoidReg)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte
  (iteArms iteTrue iteFalse)

/-! ## 1. Structural loop combinators (`det_loop_done`, `det_loop_step`) -/

section LoopUnroll

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem det_loop_done {o lb : Nat} (cnd : RAMCond numRegs) (Pre : RAMCfg numRegs → Prop)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hInv : ∀ c pc', Pre c → Pre (goto c pc'))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = true) :
    ∃ g, DetB (spec := spec) w M p o (lb + 2) Pre g (fun _ c' => Pre c') 1 :=
  detLoopDone cnd Pre hbr hInv hcnd

theorem det_loop_step {o lb t1 t2 : Nat} (cnd : RAMCond numRegs)
    (Pre Mid Post : RAMCfg numRegs → Prop) {g1 g2 : RAMCfg numRegs → RAMCfg numRegs}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o))
    (hPre : ∀ c pc', Pre c → Pre (goto c pc'))
    (hMid : ∀ c pc', Mid c → Mid (goto c pc'))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hBody : DetB (spec := spec) w M p (o + 1) lb Pre g1 (fun _ c1 => Mid c1) t1)
    (hRest : DetB (spec := spec) w M p o (lb + 2) Mid g2 (fun _ c2 => Post c2) t2) :
    ∃ g, DetB (spec := spec) w M p o (lb + 2) Pre g (fun _ c2 => Post c2) (t1 + 2 + t2) :=
  detLoopStep cnd Pre Mid Post hbr hj hPre hMid hcnd hBody hRest

theorem det_param' {A : Type} {o len t : Nat} (Pre : RAMCfg numRegs → Prop)
    (φ : RAMCfg numRegs → A) (Pa : A → RAMCfg numRegs → Prop)
    (Q : RAMCfg numRegs → RAMCfg numRegs → Prop)
    (hPa : ∀ c, Pre c → Pa (φ c) c)
    (h : ∀ a, ∃ g, DetB (spec := spec) w M p o len (Pa a) g Q t) :
    ∃ g, DetB (spec := spec) w M p o len Pre g Q t :=
  detParamEx' Pre φ Pa Q hPa h

theorem blockAt_split (o2 : Nat) {o : Nat} {a b full : List (RAMInstr numRegs)}
    (h : BlockAt p o full) (heq : full = a ++ b) (ho : o + a.length = o2 := by simp <;> omega) :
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
    (hoE : o + 1 = oE := by omega) (hoT : o + e.length + 2 = oT := by simp <;> omega) :
    BlockAt p oE e ∧ BlockAt p oT t :=
  iteArms oE oT hb hoE hoT

theorem ite_true_det' (le lt : Nat) {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {o : Nat} (hb : BlockAt p o (iteCode cnd e t o)) {Pre PreT Post : RAMCfg numRegs → Prop}
    {gT : RAMCfg numRegs → RAMCfg numRegs} {tT : Nat}
    (hT : DetB (spec := spec) w M p (o + le + 2) lt PreT gT (fun _ c' => Post c') tT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + le + 2)))
    (hle : e.length = le := by simp) (hlt : t.length = lt := by simp) :
    ∃ g, DetB (spec := spec) w M p o (le + 2 + lt) Pre g (fun _ c' => Post c') (tT + 2) :=
  iteTrue hb ⟨gT, hT⟩ hc (by simpa [hle] using hPT) (by omega) hlt (by omega)

theorem ite_false_det' (le lt : Nat) {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    {o : Nat} (hb : BlockAt p o (iteCode cnd e t o)) {Pre PreE Post : RAMCfg numRegs → Prop}
    {gE : RAMCfg numRegs → RAMCfg numRegs} {tE : Nat}
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hE : DetB (spec := spec) w M p (o + 1) le PreE gE (fun _ c' => Post c') tE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hle : e.length = le := by simp) (hlt : t.length = lt := by simp) :
    ∃ g, DetB (spec := spec) w M p o (le + 2 + lt) Pre g (fun _ c' => Post c') (tE + 2) :=
  iteFalse hb hPost ⟨gE, hE⟩ hc hPE rfl hle (by omega)

end LoopUnroll

/-! ## 2. Input heap layout (`RecordLayout`) and `RcTableAt.srk_slices` -/

section Layout

@[expose] def rTop (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (fp + (dst + 1))
@[expose] def rLeft (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rTop m0 fp dst)
@[expose] def rGhost (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rTop m0 fp dst + 1)
@[expose] def rRegA (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rLeft m0 fp dst)
@[expose] def rL1 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rLeft m0 fp dst + 1)
@[expose] def rRegB (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rL1 m0 fp dst)
@[expose] def rL2 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rL1 m0 fp dst + 1)
@[expose] def rBobR (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rL2 m0 fp dst)
@[expose] def rH0 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rL2 m0 fp dst + 1)
@[expose] def rH1 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH0 m0 fp dst + 1)
@[expose] def rEk (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH1 m0 fp dst)
@[expose] def rH2 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH1 m0 fp dst + 1)
@[expose] def rSpk (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH2 m0 fp dst)
@[expose] def rH3 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH2 m0 fp dst + 1)
@[expose] def rOpkOpt (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH3 m0 fp dst)
@[expose] def rH4 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH3 m0 fp dst + 1)
@[expose] def rPqspk (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH4 m0 fp dst)
@[expose] def rKem (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (rH4 m0 fp dst + 1)

/-- Heap pointer invariant for `((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)` at
`m0 (fp + (dst + 1))`. -/
structure RecordLayout (w fp hp0 hb0 dst : Nat) (m0 : Nat → Nat)
    (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek kem : List (BitVec 8)) (g : GhostState Bytes) : Prop where
  hdst : fp + (dst + 1) < hb0
  hhb : hb0 ≤ hp0
  htop : rTop m0 fp dst + 2 ≤ hp0
  hleft : rLeft m0 fp dst + 2 ≤ hp0
  hl1 : rL1 m0 fp dst + 2 ≤ hp0
  hl2 : rL2 m0 fp dst + 2 ≤ hp0
  hh0 : rH0 m0 fp dst + 2 ≤ hp0
  hh1 : rH1 m0 fp dst + 2 ≤ hp0
  hh2 : rH2 m0 fp dst + 2 ≤ hp0
  hh3 : rH3 m0 fp dst + 2 ≤ hp0
  hh4 : rH4 m0 fp dst + 2 ≤ hp0
  pRegA : rRegA m0 fp dst + 2 ≤ hp0
  vRegA : regA = m0 (rRegA m0 fp dst + 1) % 2 ^ 32
  pRegB : rRegB m0 fp dst + 2 ≤ hp0
  vRegB : regB = m0 (rRegB m0 fp dst + 1) % 2 ^ 32
  pBobR : rBobR m0 fp dst + 2 ≤ hp0
  vBobR : bobR = m0 (rBobR m0 fp dst + 1) % 2 ^ 32
  pSpk : rSpk m0 fp dst + 2 ≤ hp0
  vSpk : spkU = m0 (rSpk m0 fp dst + 1) % 2 ^ 32
  pPqspk : rPqspk m0 fp dst + 2 ≤ hp0
  vPqspk : pqspkU = m0 (rPqspk m0 fp dst + 1) % 2 ^ 32
  opkNone : opkOpt = none → rOpkOpt m0 fp dst = 0
  opkSome : ∀ u, opkOpt = some u →
    let cOpt := rOpkOpt m0 fp dst
    0 < cOpt ∧ cOpt + 1 ≤ hp0 ∧ m0 cOpt + 2 ≤ hp0 ∧ u = m0 (m0 cOpt + 1) % 2 ^ 32
  bEk : BlobAt w m0 hb0 hp0 (rEk m0 fp dst) (BitCodec.encode ek)
  fEk : Fits w (9 * ek.length + 1)
  bKem : BlobAt w m0 hb0 hp0 (rKem m0 fp dst) (BitCodec.encode kem)
  fKem : Fits w (9 * kem.length + 1)
  bGhost : BlobAt w m0 hb0 hp0 (rGhost m0 fp dst) (BitCodec.encode g)
  fGhost : Fits w (BitCodec.encode g).length

theorem blobAt_mono_ext {w hb hp hp' p : Nat} {m0 m1 : Nat → Nat} {bs : List Bool}
    (hw0 : 0 < w) (hb0 : BlobAt w m0 hb hp p bs) (hle : hp ≤ hp')
    (hm : ∀ x, x < hp → m1 x = m0 x) :
    BlobAt w m1 hb hp' p bs := by
  obtain ⟨h0, h1, h2, hunp⟩ := hb0
  refine ⟨?_, h1, by omega, ?_⟩
  · rw [hm p (by omega)]; exact h0
  · rw [Templates.BitStream.unpackWords_eq_iff_sb hw0] at hunp ⊢
    intro i hi
    have hdiv := Templates.ConvFin.div_lt_wordsFor hw0 hi
    unfold sb
    rw [hm (p + 1 + i / w) (by omega)]
    exact hunp i hi

/-- Lockstep extraction of `senderRatchetKey` slices along `RcTableAt`. -/
@[expose] def SrkTableAt (w : Nat) (m : Nat → Nat) (a hp : Nat) :
    Nat → List PublicKey → Prop
  | _, [] => True
  | p, srk :: srks =>
    p + 2 < hp ∧
    SliceAt w m a hp (m (p + 1)) (BitCodec.encode srk) ∧
    SrkTableAt w m a hp (m (p + 2)) srks

theorem RcTableAt.srk_slices {w a hp0 hp1 : Nat} {m0 m1 : Nat → Nat}
    (hm0 : ∀ x, x < hp0 → m1 x = m0 x) :
    ∀ (p S : Nat) (rcs : List ReceiverChain) (tail : List Bool),
      p + tblSize rcs ≤ hp1 →
      hp0 ≤ hp1 →
      RcTableAt m1 p S rcs →
      SliceAt w m0 a hp0 S (BitCodec.encode rcs ++ tail) →
      SrkTableAt w m1 a hp1 p (rcs.map (·.senderRatchetKey))
  | _, _, [], _, _, _, _, _ => trivial
  | p, S, rc :: rcs, tail, hp_le, h01, ⟨_, hS1, hp2, _, hrest⟩, hsl => by
    rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl
    have hsl1 := hsl.right
    simp only [List.length_singleton] at hsl1
    have hsl_rc := hsl1.left
    have hsl_rcs := hsl1.right
    rw [encode_receiverChain_eq] at hsl_rc
    have hsl_srk : SliceAt w m1 a hp1 (S + 1) (BitCodec.encode rc.senderRatchetKey) :=
      (hsl_rc.left.ext_mem hm0).mono_hp h01
    simp only [tblSize] at hp_le
    refine ⟨by omega, by rwa [hS1], ?_⟩
    rw [hp2]
    exact RcTableAt.srk_slices hm0 (p + 3 + 2 * rc.messageKeys.length)
      (S + 1 + (BitCodec.encode rc).length) rcs tail (by omega) h01 hrest hsl_rcs

end Layout

/-! ## 3. Code definitions (`prologueCode`, `stageACode`, `stage0ACode`) -/

section CodeDefs

@[expose] def ldArgX (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 dst, .const u5 1, .bin .add u1 u1 u5, .bin .add u1 regFp u1, .load xF u1]

@[expose] def maskLoad32E : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add u1 u1 u5, .load xA u1] ++
    const32 u3 ++
    [.bin .shiftLeft u3 u5 u3, .bin .sub u3 u3 u5, .bin .and xA xA u3]

@[expose] def pro0Code (w dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 1, .const xW w,
   .bin .sub xMask xW u1, .bin .shiftLeft u2 u1 xMask,
   .bin .sub xMask u2 u1, .bin .add xMask u2 xMask] ++
    ldArgX dst ++
    [.const u5 1, .bin .add u1 xF u5, .load xA u1, .bin .add xA xA u5] ++
    stScr 1 xA ++
    [.const xS 0] ++ rdBitCode ++
    stScr 2 u3 ++ [.copy xB u3]

@[expose] def pro1aCode : List (RAMInstr numRegs) :=
  [.load xF xF, .load u1 xF] ++ maskLoad32E ++ [.copy xE xA] ++
    [.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++ maskLoad32E ++ [.copy xD xA]

@[expose] def pro1bCode : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++ maskLoad32E ++
    [.const u2 1, .bin .sub u2 u2 xB,
     .bin .mul u3 xB xA, .bin .mul u4 u2 xD, .bin .add u3 u3 u4] ++ stScr 9 u3 ++
    [.bin .mul u3 xB xD, .bin .mul u4 u2 xE, .bin .add u3 u3 u4] ++ stScr 10 u3

@[expose] def pro2Code : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xF xF u5, .load xF xF, .bin .add xF xF u5, .load xF xF,
   .load u1 xF] ++ stScr 4 u1 ++
    [.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++ maskLoad32E ++ stScr 11 xA ++
    [.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF, .const u4 0]

@[expose] def pro3Code (o : Nat) : List (RAMInstr numRegs) :=
  iteCode (.eq u1 u4)
    ([.load u1 u1] ++ maskLoad32E ++ [.const u2 1] ++ stScr 12 u2 ++ stScr 13 xA)
    ([.const u2 0] ++ stScr 12 u2 ++ stScr 13 u2)
    o

@[expose] def pro4Code : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++ maskLoad32E ++ stScr 14 xA ++
    [.const u5 1, .bin .add u1 xF u5, .load u1 u1] ++ stScr 5 u1 ++
    [.const u1 0] ++ stScr 3 u1 ++ stScr 15 u1 ++
    [.const u1 8, .const u5 8, .bin .add u1 u1 u5, .bin .add u1 regHp u1] ++ stScr 6 u1 ++
    ldScr 1 xA ++ [.const xS 1]

@[expose] def prologueCode (w dst o : Nat) : List (RAMInstr numRegs) :=
  pro0Code w dst ++ pro1aCode ++ pro1bCode ++ pro2Code ++ pro3Code (o + 119) ++ pro4Code

/-- Add `r` (`r ≠ u1, r ≠ u5`) into `mem[hp + 3]` (`sTotLen`, 7 instructions). -/
@[expose] def addTot (r : Fin numRegs) : List (RAMInstr numRegs) :=
  ldScr 3 u1 ++ [.bin .add u1 u1 r] ++ stScr 3 u1

@[expose] def segA1aCode (o : Nat) : List (RAMInstr numRegs) :=
  rdKCode 4 8 ++ [.copy xA u3] ++ u32FldLenCode (o + 28) ++
    constByte u2 35#8 ++ [.bin .add u3 u3 u2] ++ addTot u3 ++ ldScr 1 xA ++
    const32 u4 ++ const256 u5 ++ [.bin .add u4 u4 u5, .bin .add xS xS u4]

@[expose] def segA1bCode : List (RAMInstr numRegs) :=
  rdBitCode ++
    const256 u5 ++ [.bin .mul u5 u5 u3, .const u4 1, .bin .add u5 u5 u4, .bin .add xS xS u5] ++
    constByte u2 35#8 ++ [.bin .mul u2 u2 u3] ++ addTot u2 ++
    const256 u5 ++ [.bin .add xS xS u5]

@[expose] def segA1cCode (o : Nat) : List (RAMInstr numRegs) :=
  rdKCode 4 8 ++ const32 u5 ++ [.bin .add xS xS u5, .copy xA u3] ++
    u32FldLenCode (o + 33) ++
    constByte u2 34#8 ++ [.bin .add u3 u3 u2] ++ addTot u3 ++ ldScr 1 xA

@[expose] def segA1Code (o : Nat) : List (RAMInstr numRegs) :=
  segA1aCode o ++ segA1bCode ++ segA1cCode (o + 105)

@[expose] def scSomeArm (oE : Nat) : List (RAMInstr numRegs) :=
  const256 u5 ++ [.const u2 3, .bin .mul u5 u5 u2, .bin .add xS xS u5] ++
    rdKCode 4 8 ++ const32 u5 ++ [.bin .add xS xS u5, .copy xA u3] ++
    u32FldLenCode (oE + 40) ++
    constByte u2 107#8 ++ [.bin .add u3 u3 u2] ++ addTot u3 ++ ldScr 1 xA

@[expose] def segA2Code (o : Nat) : List (RAMInstr numRegs) :=
  rdBitCode ++ [.const u5 1, .bin .add xS xS u5] ++
    iteCode (.eq u3 u4) (scSomeArm (o + 12)) [] (o + 11)

@[expose] def mkScanBody (oB : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xS xS u5] ++
    scan1BytesCode (oB + 2) ++
    rdKCode 4 8 ++ const32 u5 ++ [.bin .add xS xS u5] ++
    mkBodyLenCode (oB + 61) ++
    ldScr 6 u1 ++
    [.store u1 xF, .const u4 1, .bin .add u2 u1 u4, .store u2 xE,
     .const u4 2, .bin .add u1 u1 u4] ++ stScr 6 u1 ++
    [.copy xA xF] ++ maskMod64XACode ++ lebLenCode (oB + 128) ++
    [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xF] ++
    ldScr 0 u1 ++ [.bin .add u1 u1 u3] ++ stScr 0 u1 ++
    ldScr 1 xA ++ rdBitCode

@[expose] def mkScanLoop (oM : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oM + 160 + 2) :: (mkScanBody (oM + 1) ++ [.jump oM])

@[expose] def rcHeadCode : List (RAMInstr numRegs) :=
  ldScr 6 u1 ++ stScr 7 u1 ++
    [.const u4 1, .bin .add u2 xS u4, .bin .add u3 u1 u4, .store u3 u2,
     .const u4 3, .bin .add u1 u1 u4] ++ stScr 6 u1 ++
    ldScr 15 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 15 u1 ++
    constByte u1 35#8 ++ stScr 0 u1 ++
    const256 u5 ++ [.const u4 1, .bin .add u5 u5 u4, .bin .add xS xS u5] ++
    rdBitCode ++ [.const u5 1, .bin .add xS xS u5]

@[expose] def ckSomeArm (oC : Nat) : List (RAMInstr numRegs) :=
  const256 u5 ++ [.bin .add xS xS u5] ++
    rdKCode 4 8 ++ const32 u5 ++ [.bin .add xS xS u5, .copy xA u3] ++
    u32FldLenCode (oC + 38) ++
    constByte u2 36#8 ++ [.bin .add u2 u2 u3] ++
    ldScr 0 u1 ++ [.bin .add u1 u1 u2] ++ stScr 0 u1 ++ ldScr 1 xA

@[expose] def rcTailCode (oT : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xS xS u5] ++
    ldScr 0 xF ++ ldScr 7 u1 ++ ldScr 6 u2 ++
    [.store u1 xF, .const u4 2, .bin .add u1 u1 u4, .store u1 u2, .copy xA xF] ++
    maskMod64XACode ++ lebLenCode (oT + 25) ++
    [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xF] ++
    addTot u3 ++ ldScr 1 xA ++ rdBitCode

@[expose] def rcScanBody (oR : Nat) : List (RAMInstr numRegs) :=
  rcHeadCode ++
    iteCode (.eq u3 u4) (ckSomeArm (oR + 50)) [] (oR + 49) ++
    rdBitCode ++
    mkScanLoop (oR + 130) ++
    rcTailCode (oR + 292)

@[expose] def rcScanLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u3 u4) (oL + 349 + 2) :: (rcScanBody (oL + 1) ++ [.jump oL])

@[expose] def segA3Code (o : Nat) : List (RAMInstr numRegs) :=
  rdBitCode ++ rcScanLoop (o + 9) ++ [.const u5 1, .bin .add xS xS u5]

@[expose] def pendAliceArm (oA : Nat) : List (RAMInstr numRegs) :=
  [.const u1 2] ++ stScr 8 u1 ++ ldScr 12 u2 ++ [.const u4 0] ++
    iteCode (.eq u2 u4)
      (ldScr 13 xA ++ lebLenCode (oA + 12) ++ [.const u4 1, .bin .add xF u3 u4])
      [.const xF 0]
      (oA + 8) ++
    ldScr 11 xA ++ i32FldLenCode (oA + 29) ++ [.bin .add xF xF u3] ++
    ldScr 14 xA ++ u32FldLenCode (oA + 60) ++
    constByte u2 100#8 ++
    [.const u5 4, .bin .shiftLeft u2 u2 u5, .const u5 12, .bin .add u2 u2 u5,
     .bin .add u2 u2 xF, .bin .add u2 u2 u3] ++
    addTot u2 ++ ldScr 1 xA

@[expose] def pendBobArm : List (RAMInstr numRegs) :=
  [.const u1 1] ++ stScr 8 u1 ++ constByte u2 37#8 ++ addTot u2

@[expose] def pendTrueArm (oP : Nat) : List (RAMInstr numRegs) :=
  ldScr 2 u2 ++ [.const u4 0] ++
    iteCode (.eq u2 u4) pendBobArm (pendAliceArm (oP + 22)) (oP + 4)

@[expose] def segA4Code (o : Nat) : List (RAMInstr numRegs) :=
  rdBitCode ++ [.const u5 1, .bin .add xS xS u5] ++
    iteCode (.eq u3 u4) (pendTrueArm (o + 12)) ([.const u1 0] ++ stScr 8 u1) (o + 11)

@[expose] def segA5Code (o : Nat) : List (RAMInstr numRegs) :=
  ldScr 9 xA ++ u32FldLenCode (o + 3) ++ addTot u3 ++
    ldScr 10 xA ++ u32FldLenCode (o + 29) ++
    constByte u2 35#8 ++ [.bin .add u3 u3 u2] ++ addTot u3 ++ ldScr 1 xA

@[expose] def segA6Code (o : Nat) : List (RAMInstr numRegs) :=
  scan1BytesCode o ++ [.const u1 0] ++
    iteCode (.eq xE u1)
      ([.copy xA xE] ++ maskMod64XACode ++ lebLenCode (o + 39) ++
        [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xE] ++ addTot u3)
      []
      (o + 28)

@[expose] def copyScrBody : List (RAMInstr numRegs) :=
  [.bin .add u1 regHp xF, .load u2 u1, .bin .add u1 xE xF, .store u1 u2,
   .const u5 1, .bin .add xF xF u5]

@[expose] def copyScrLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xF u4) (oL + 6 + 2) :: (copyScrBody ++ [.jump oL])

@[expose] def segA7Code (w o : Nat) : List (RAMInstr numRegs) :=
  ldScr 6 xE ++ [.const xF 1, .const u4 8, .const u5 8, .bin .add u4 u4 u5] ++
    copyScrLoop (o + 7) ++
    [.const u4 8, .const u5 8, .bin .add u4 u4 u5, .bin .add u4 regHp u4,
     .const u5 6, .bin .add u1 xE u5, .store u1 u4,
     .const u5 7, .bin .add u1 xE u5, .store u1 u4,
     .copy regHp xE] ++
    append17SetupCode w ++
    ldScr 2 u3 ++ emitField17Code 1 ++
    const768000 u1 ++ [.store regHp u1] ++ ldScr 1 xA ++ [.const xS 1]

@[expose] def stageACode (w o : Nat) : List (RAMInstr numRegs) :=
  segA1Code o ++
    segA2Code (o + 170) ++
    segA3Code (o + 255) ++
    segA4Code (o + 617) ++
    segA5Code (o + 753) ++
    segA6Code (o + 814) ++
    segA7Code w (o + 874)

@[expose] def stage0ACode (w dst o : Nat) : List (RAMInstr numRegs) :=
  prologueCode w dst o ++ stageACode w (o + 187)

@[simp] theorem ldArgX_length (dst : Nat) : (ldArgX dst).length = 5 := rfl
@[simp] theorem maskLoad32E_length : maskLoad32E.length = 10 := rfl
@[simp] theorem pro0Code_length (w dst : Nat) : (pro0Code w dst).length = 32 := rfl
@[simp] theorem pro1aCode_length : pro1aCode.length = 28 := rfl
@[simp] theorem pro1bCode_length : pro1bCode.length = 28 := rfl
@[simp] theorem pro2Code_length : pro2Code.length = 31 := rfl
@[simp] theorem pro3Code_length (o : Nat) : (pro3Code o).length = 27 := rfl
@[simp] theorem pro4Code_length : pro4Code.length = 41 := rfl
@[simp] theorem prologueCode_length (w dst o : Nat) : (prologueCode w dst o).length = 187 := by
  simp [prologueCode]
@[simp] theorem addTot_length (r : Fin numRegs) : (addTot r).length = 7 := rfl
@[simp] theorem segA1aCode_length (o : Nat) : (segA1aCode o).length = 70 := by
  simp [segA1aCode]
@[simp] theorem segA1bCode_length : segA1bCode.length = 35 := rfl
@[simp] theorem segA1cCode_length (o : Nat) : (segA1cCode o).length = 65 := by
  simp [segA1cCode]
@[simp] theorem segA1Code_length (o : Nat) : (segA1Code o).length = 170 := by
  simp [segA1Code]
@[simp] theorem scSomeArm_length (oE : Nat) : (scSomeArm oE).length = 72 := by
  simp [scSomeArm]
@[simp] theorem segA2Code_length (o : Nat) : (segA2Code o).length = 85 := by
  simp [segA2Code]
@[simp] theorem mkScanBody_length (oB : Nat) : (mkScanBody oB).length = 160 := by
  simp [mkScanBody]
@[simp] theorem mkScanLoop_length (oM : Nat) : (mkScanLoop oM).length = 162 := by
  simp [mkScanLoop]
@[simp] theorem rcHeadCode_length : rcHeadCode.length = 49 := rfl
@[simp] theorem ckSomeArm_length (oC : Nat) : (ckSomeArm oC).length = 70 := by
  simp [ckSomeArm]
@[simp] theorem rcTailCode_length (oT : Nat) : (rcTailCode oT).length = 57 := by
  simp [rcTailCode]
@[simp] theorem rcScanBody_length (oR : Nat) : (rcScanBody oR).length = 349 := by
  simp [rcScanBody]
@[simp] theorem rcScanLoop_length (oL : Nat) : (rcScanLoop oL).length = 351 := by
  simp [rcScanLoop]
@[simp] theorem segA3Code_length (o : Nat) : (segA3Code o).length = 362 := by
  simp [segA3Code]
@[simp] theorem pendAliceArm_length (oA : Nat) : (pendAliceArm oA).length = 97 := by
  simp [pendAliceArm]
@[simp] theorem pendBobArm_length : pendBobArm.length = 16 := rfl
@[simp] theorem pendTrueArm_length (oP : Nat) : (pendTrueArm oP).length = 119 := by
  simp [pendTrueArm]
@[simp] theorem segA4Code_length (o : Nat) : (segA4Code o).length = 136 := by
  simp [segA4Code]
@[simp] theorem segA5Code_length (o : Nat) : (segA5Code o).length = 61 := by
  simp [segA5Code]
@[simp] theorem segA6Code_length (o : Nat) : (segA6Code o).length = 60 := by
  simp [segA6Code]
@[simp] theorem copyScrBody_length : copyScrBody.length = 6 := rfl
@[simp] theorem copyScrLoop_length (oL : Nat) : (copyScrLoop oL).length = 8 := rfl
@[simp] theorem segA7Code_length (w o : Nat) : (segA7Code w o).length = 74 := by
  simp [segA7Code]
@[simp] theorem stageACode_length (w o : Nat) : (stageACode w o).length = 948 := by
  simp [stageACode]
@[simp] theorem stage0ACode_length (w dst o : Nat) : (stage0ACode w dst o).length = 1135 := by
  simp [stage0ACode]

end CodeDefs

/-! ## 4. `SmallP N` lemmas (zero wide bits at `15 ≤ N`, `w ≤ N`, `dst ≤ N`) -/

section SmallPStage0A

private theorem sp_rdK_48 {N : Nat} (hN : 15 ≤ N) : SmallP N (rdKCode 4 8) := by smallP_auto
private theorem sp_u32FldLen {N oU : Nat} (hN : 15 ≤ N) (hoU : oU + 25 ≤ N) : SmallP N (u32FldLenCode oU) := by
  unfold u32FldLenCode
  refine ⟨by simp [SmallF]; try omega, ?_⟩
  apply AutoTemplatesIte.smallP_iteCode
  · exact smallP_append.mpr ⟨sp_lebLen hN (by omega), by simp [SmallP, SmallF]; try omega⟩
  · simp [SmallP, SmallF]; try omega
  · simp only [List.length_append, List.length_cons, List.length_nil, EncodeSessionRecord.lebLenCode_length]; omega

private theorem sp_i32FldLen {N oI : Nat} (hN : 15 ≤ N) (hoI : oI + 35 ≤ N) : SmallP N (i32FldLenCode oI) := by
  have hSext : SmallP N EncodeSessionRecord.sext32XACode := by smallP_auto
  unfold i32FldLenCode
  refine ⟨by simp [SmallF]; try omega, ?_⟩
  apply AutoTemplatesIte.smallP_iteCode
  · exact smallP_append.mpr ⟨smallP_append.mpr ⟨hSext, sp_lebLen hN (by omega)⟩, by simp [SmallP, SmallF]; try omega⟩
  · simp [SmallP, SmallF]; try omega
  · simp only [List.length_append, List.length_cons, List.length_nil,
      EncodeSessionRecord.sext32XACode_length, EncodeSessionRecord.lebLenCode_length]; omega

private theorem sp_prologue {N w dst o : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hdst : dst ≤ N) (ho : o + 187 ≤ N) :
    SmallP N (prologueCode w dst o) := by smallP_auto [sp_rdBit]

private theorem sp_segA1 {N o : Nat} (hN : 15 ≤ N) (ho : o + 170 ≤ N) :
    SmallP N (segA1Code o) := by smallP_auto [sp_rdBit, sp_lebLen, sp_rdK_48]

private theorem sp_segA2 {N o : Nat} (hN : 15 ≤ N) (ho : o + 85 ≤ N) :
    SmallP N (segA2Code o) := by smallP_auto [sp_rdBit, sp_lebLen, sp_rdK_48]

private theorem sp_mkScanLoop {N oM : Nat} (hN : 15 ≤ N) (hoM : oM + 162 ≤ N) :
    SmallP N (mkScanLoop oM) := by
  have h1 : SmallP N (mkBodyLenCode (oM + 1 + 61)) := by smallP_auto [sp_lebLen]
  have h2 : SmallP N (scan1BytesCode (oM + 1 + 2)) := by smallP_auto [sp_rdBit]
  have h3 : SmallP N (lebLenCode (oM + 1 + 128)) := sp_lebLen hN (by omega)
  unfold mkScanLoop mkScanBody
  refine ⟨by simp [SmallF]; omega, ?_⟩
  simp only [smallP_append, h2, sp_rdK_48 hN, h1, h3, sp_rdBit hN, and_true]
  repeat' constructor
  all_goals first | exact trivial | (simp [SmallF]; try omega)

private theorem sp_segA3 {N o : Nat} (hN : 15 ≤ N) (ho : o + 362 ≤ N) :
    SmallP N (segA3Code o) := by
  have hck : SmallP N (ckSomeArm (o + 9 + 1 + 50)) := by smallP_auto [sp_lebLen, sp_rdK_48]
  have hmk : SmallP N (mkScanLoop (o + 9 + 1 + 130)) := sp_mkScanLoop hN (by omega)
  have htl : SmallP N (rcTailCode (o + 9 + 1 + 292)) := by
    have hLeb : SmallP N (lebLenCode (o + 9 + 1 + 292 + 25)) := sp_lebLen hN (by omega)
    unfold rcTailCode; simp only [smallP_append, hLeb, sp_rdBit hN, and_true]
    (repeat' constructor) <;> first | exact trivial | (simp [SmallF]; try omega)
  have hrc : SmallP N (rcScanLoop (o + 9)) := by
    unfold rcScanLoop rcScanBody
    refine ⟨by simp [SmallF]; omega, ?_⟩
    simp only [smallP_append, sp_rdBit hN, hmk, htl, and_true]
    refine ⟨⟨by (repeat' constructor) <;> first | exact trivial | (simp [SmallF]; try omega), ?_⟩,
      by simp [SmallP, SmallF]; omega⟩
    apply AutoTemplatesIte.smallP_iteCode
    · exact hck
    · trivial
    · simp only [ckSomeArm_length, List.length_nil]; omega
  unfold segA3Code; simp only [smallP_append, sp_rdBit hN, hrc, true_and]
  smallP_auto

private theorem sp_segA4 {N o : Nat} (hN : 15 ≤ N) (ho : o + 136 ≤ N) :
    SmallP N (segA4Code o) := by
  have hal : SmallP N (pendAliceArm (o + 12 + 22)) := by
    have hi32 : SmallP N (i32FldLenCode (o + 12 + 22 + 29)) := sp_i32FldLen hN (by omega)
    have hu32 : SmallP N (u32FldLenCode (o + 12 + 22 + 60)) := sp_u32FldLen hN (by omega)
    unfold pendAliceArm
    simp only [smallP_append, hi32, hu32, and_true]
    (repeat' constructor) <;> first | exact trivial | (simp [SmallF]; try omega)
  unfold segA4Code; simp only [smallP_append, sp_rdBit hN, true_and]
  refine ⟨by smallP_auto, ?_⟩
  apply AutoTemplatesIte.smallP_iteCode
  · unfold pendTrueArm; simp only [smallP_append]
    refine ⟨by (repeat' constructor) <;> first | exact trivial | (simp [SmallF]; try omega), ?_⟩
    apply AutoTemplatesIte.smallP_iteCode
    · smallP_auto
    · exact hal
    · simp only [pendBobArm_length, pendAliceArm_length]; omega
  · smallP_auto
  · simp only [List.length_append, List.length_cons, List.length_nil,
      pendTrueArm_length, EncodeSessionRecord.stScr_length]; omega

private theorem sp_segA567 {N w o : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (ho : o + 948 ≤ N) :
    SmallP N (segA5Code (o + 753)) ∧ SmallP N (segA6Code (o + 814)) ∧ SmallP N (segA7Code w (o + 874)) := by
  have hu1 : SmallP N (u32FldLenCode (o + 753 + 3)) := sp_u32FldLen hN (by omega)
  have hu2 : SmallP N (u32FldLenCode (o + 753 + 29)) := sp_u32FldLen hN (by omega)
  have hSc : SmallP N (scan1BytesCode (o + 814)) := by smallP_auto [sp_rdBit]
  have hLb : SmallP N (lebLenCode (o + 814 + 39)) := sp_lebLen hN (by omega)
  refine ⟨?_, ?_, by smallP_auto [sp_wrCode]⟩
  · unfold segA5Code; simp only [smallP_append, hu1, hu2, and_true]
    (repeat' constructor) <;> first | exact trivial | (simp [SmallF]; try omega)
  · unfold segA6Code; simp only [smallP_append, hSc, true_and]
    refine ⟨by simp [SmallP, SmallF]; try omega, ?_⟩
    apply AutoTemplatesIte.smallP_iteCode
    · simp only [smallP_append, hLb, and_true]
      (repeat' constructor) <;> first | exact trivial | (simp [SmallF]; try omega)
    · trivial
    · simp only [List.length_append, List.length_cons, List.length_nil,
        EncodeSessionRecord.maskMod64XACode_length, EncodeSessionRecord.lebLenCode_length,
        addTot_length]; omega

theorem sp_stage0A {N w dst o : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hdst : dst ≤ N)
    (ho : o + 1135 ≤ N) : SmallP N (stage0ACode w dst o) := by
  obtain ⟨hA5, hA6, hA7⟩ := sp_segA567 (o := o + 187) hN hwN (by omega)
  unfold stage0ACode stageACode
  simp only [smallP_append, sp_prologue (o := o) hN hwN hdst (by omega),
    sp_segA1 (o := o + 187) hN (by omega), sp_segA2 (o := o + 187 + 170) hN (by omega),
    sp_segA3 (o := o + 187 + 255) hN (by omega), sp_segA4 (o := o + 187 + 617) hN (by omega),
    hA5, hA6, hA7, and_self]

end SmallPStage0A

/-! ## 5. Stage 0 (`prologue_det`) and Stage (a) (`stageA_det`, `stage0A_det`) proofs -/

section Stage0AProofs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Machine state during Stage (a)'s single-pass scan of `BitCodec.encode g`. -/
@[expose] def ScanSt (w fp hp0 : Nat) (m0 : Nat → Nat) (q0 a_g S tot rcPos rcCnt : Nat)
    (isB : Bool) (pEk pKem remReg locReg spkU : Nat) (opkOpt : Option Nat) (pqspkU : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp0 ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
  c.data.regs xA = a_g ∧ c.data.regs xS = S ∧
  (∀ x, x < hp0 → c.data.mem x = m0 x) ∧
  c.data.mem (hp0 + 1) = a_g ∧
  c.data.mem (hp0 + 2) = isB.toNat ∧
  c.data.mem (hp0 + 3) = tot ∧
  c.data.mem (hp0 + 4) = pEk ∧
  c.data.mem (hp0 + 5) = pKem ∧
  c.data.mem (hp0 + 6) = rcPos ∧
  c.data.mem (hp0 + 9) = remReg ∧
  c.data.mem (hp0 + 10) = locReg ∧
  c.data.mem (hp0 + 11) = spkU ∧
  c.data.mem (hp0 + 12) = (if opkOpt.isSome then 1 else 0) ∧
  c.data.mem (hp0 + 13) = opkOpt.getD 0 ∧
  c.data.mem (hp0 + 14) = pqspkU ∧
  c.data.mem (hp0 + 15) = rcCnt

theorem scanSt_goto {w fp hp0 : Nat} {m0 : Nat → Nat} {q0 a_g S tot rcPos rcCnt : Nat}
    {isB : Bool} {pEk pKem remReg locReg spkU : Nat} {opkOpt : Option Nat} {pqspkU : Nat}
    {c : RAMCfg numRegs} (pc' : Nat)
    (h : ScanSt w fp hp0 m0 q0 a_g S tot rcPos rcCnt isB pEk pKem remReg locReg spkU opkOpt
      pqspkU c) :
    ScanSt w fp hp0 m0 q0 a_g S tot rcPos rcCnt isB pEk pKem remReg locReg spkU opkOpt
      pqspkU (goto c pc') := h

private structure ScanCtx where
  fp : Nat
  hp0 : Nat
  m0 : Nat → Nat
  q0 : Nat
  a_g : Nat
  isB : Bool
  pEk : Nat
  pKem : Nat
  remReg : Nat
  locReg : Nat
  spkU : Nat
  opkOpt : Option Nat
  pqspkU : Nat

private abbrev SSt (w : Nat) (K : ScanCtx) (S tot rcPos rcCnt : Nat) : RAMCfg numRegs → Prop :=
  ScanSt w K.fp K.hp0 K.m0 K.q0 K.a_g S tot rcPos rcCnt K.isB K.pEk K.pKem K.remReg K.locReg
    K.spkU K.opkOpt K.pqspkU

private abbrev SCarry (w : Nat) (K : ScanCtx) (S tot rcPos rcCnt : Nat)
    (c : RAMCfg numRegs) : Prop :=
  ∃ c0, SSt w K S tot rcPos rcCnt c0 ∧ c.queries = K.q0 ∧ c.data.mem = c0.data.mem ∧
    ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = c0.data.regs i

private abbrev BRegs (w : Nat) (K : ScanCtx) (m : Nat → Nat) (S : Nat)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = K.q0 ∧ c.data.mem = m ∧ c.data.regs regFp = K.fp ∧ c.data.regs regHp = K.hp0 ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xS = S

private abbrev SMem (K : ScanCtx) (tot hp1 mode rcCnt : Nat)
    (rcs : List ReceiverChain) (S_rcs : Nat) (c : RAMCfg numRegs) : Prop :=
  (∀ x, x < K.hp0 → c.data.mem x = K.m0 x) ∧
  c.data.mem (K.hp0 + 1) = K.a_g ∧ c.data.mem (K.hp0 + 2) = K.isB.toNat ∧
  c.data.mem (K.hp0 + 3) = tot ∧ c.data.mem (K.hp0 + 4) = K.pEk ∧
  c.data.mem (K.hp0 + 5) = K.pKem ∧ c.data.mem (K.hp0 + 6) = hp1 ∧
  c.data.mem (K.hp0 + 8) = mode ∧ c.data.mem (K.hp0 + 9) = K.remReg ∧
  c.data.mem (K.hp0 + 10) = K.locReg ∧ c.data.mem (K.hp0 + 11) = K.spkU ∧
  c.data.mem (K.hp0 + 12) = (if K.opkOpt.isSome then 1 else 0) ∧
  c.data.mem (K.hp0 + 13) = K.opkOpt.getD 0 ∧ c.data.mem (K.hp0 + 14) = K.pqspkU ∧
  c.data.mem (K.hp0 + 15) = rcCnt ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs

private theorem smem_of_sSt {K : ScanCtx} {S tot hp1 mode rcCnt S_rcs : Nat}
    {rcs : List ReceiverChain} {c0 c : RAMCfg numRegs}
    (hS : SSt w K S tot hp1 rcCnt c0) (hm8 : c0.data.mem (K.hp0 + 8) = mode)
    (hrc : RcTableAt c0.data.mem (K.hp0 + 16) S_rcs rcs) (hm : c.data.mem = c0.data.mem) :
    SMem K tot hp1 mode rcCnt rcs S_rcs c := by
  obtain ⟨_, _, _, _, _, _, _, hlo, h1, h2, h3, h4, h5, h6, h9, h10, h11, h12, h13, h14, h15⟩ := hS
  rw [SMem, hm]; exact ⟨hlo, h1, h2, h3, h4, h5, h6, hm8, h9, h10, h11, h12, h13, h14, h15, hrc⟩

private theorem smem_upd3 {K : ScanCtx} {tot tot' hp1 mode rcCnt S_rcs : Nat}
    {rcs : List ReceiverChain} {c0 c' : RAMCfg numRegs}
    (hM : SMem K tot hp1 mode rcCnt rcs S_rcs c0)
    (hmem : c'.data.mem = Function.update c0.data.mem (K.hp0 + 3) tot') :
    SMem K tot' hp1 mode rcCnt rcs S_rcs c' := by
  obtain ⟨hlo, h1, h2, _, h4, h5, h6, h8, h9, h10, h11, h12, h13, h14, h15, hrc⟩ := hM
  have hk : ∀ z, z ≠ K.hp0 + 3 → c'.data.mem z = c0.data.mem z := fun z hz => by rw [hmem, Function.update_of_ne hz]
  exact ⟨fun x hx => (hk x (by omega)).trans (hlo x hx),
    (hk _ (by omega)).trans h1, (hk _ (by omega)).trans h2, by rw [hmem]; simp,
    (hk _ (by omega)).trans h4, (hk _ (by omega)).trans h5, (hk _ (by omega)).trans h6,
    (hk _ (by omega)).trans h8, (hk _ (by omega)).trans h9, (hk _ (by omega)).trans h10,
    (hk _ (by omega)).trans h11, (hk _ (by omega)).trans h12, (hk _ (by omega)).trans h13,
    (hk _ (by omega)).trans h14, (hk _ (by omega)).trans h15,
    hrc.ext (K.hp0 + 16) S_rcs rcs (fun x hx1 _ => hk x (by omega))⟩

private theorem sSt_of_smem {K : ScanCtx} {S tot hp1 mode rcCnt S_rcs : Nat}
    {rcs : List ReceiverChain} {c : RAMCfg numRegs}
    (hq : c.queries = K.q0) (hFp : c.data.regs regFp = K.fp) (hHp : c.data.regs regHp = K.hp0)
    (hW : c.data.regs xW = w) (hM : c.data.regs xMask = 2 ^ w - 1)
    (hxA : c.data.regs xA = K.a_g) (hxS : c.data.regs xS = S)
    (hMem : SMem K tot hp1 mode rcCnt rcs S_rcs c) :
    SSt w K S tot hp1 rcCnt c ∧ c.data.mem (K.hp0 + 8) = mode ∧
      RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs := by
  obtain ⟨hlo, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11, h12, h13, h14, h15, hrc⟩ := hMem
  exact ⟨⟨hq, hFp, hHp, hW, hM, hxA, hxS, hlo, h1, h2, h3, h4, h5, h6, h9, h10, h11, h12, h13, h14, h15⟩, h8, hrc⟩

private theorem scanSt_upd {K : ScanCtx} {S S' tot tot' rcPos rcPos' rcCnt rcCnt' : Nat}
    {c c' : RAMCfg numRegs} (hS : SSt w K S tot rcPos rcCnt c)
    (hq : c'.queries = K.q0) (hFp : c'.data.regs regFp = K.fp) (hHp : c'.data.regs regHp = K.hp0)
    (hW : c'.data.regs xW = w) (hM : c'.data.regs xMask = 2 ^ w - 1)
    (hxA : c'.data.regs xA = K.a_g) (hxS : c'.data.regs xS = S')
    (hkeep : ∀ z, z < K.hp0 + 16 → z ≠ K.hp0 → z ≠ K.hp0 + 3 → z ≠ K.hp0 + 6 → z ≠ K.hp0 + 7 →
      z ≠ K.hp0 + 8 → z ≠ K.hp0 + 15 → c'.data.mem z = c.data.mem z)
    (hm3 : c'.data.mem (K.hp0 + 3) = tot') (hm6 : c'.data.mem (K.hp0 + 6) = rcPos')
    (hm15 : c'.data.mem (K.hp0 + 15) = rcCnt') :
    SSt w K S' tot' rcPos' rcCnt' c' := by
  obtain ⟨_, _, _, _, _, _, _, hlo, h1, h2, _, h4, h5, _, h9, h10, h11, h12, h13, h14, _⟩ := hS
  have hk := fun k (h16 : k < 16) (h0 : k ≠ 0) (h3 : k ≠ 3) (h6 : k ≠ 6) (h7 : k ≠ 7)
    (h8 : k ≠ 8) (h15 : k ≠ 15) =>
    hkeep (K.hp0 + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨hq, hFp, hHp, hW, hM, hxA, hxS,
    fun x hx => (hkeep x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (hlo x hx),
    (hk 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1,
    (hk 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2, hm3,
    (hk 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4,
    (hk 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5, hm6,
    (hk 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9,
    (hk 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10,
    (hk 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11,
    (hk 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12,
    (hk 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13,
    (hk 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14, hm15⟩

private theorem scanSt_of_mem_eq {K : ScanCtx} {S S' tot rcPos rcCnt : Nat}
    {c c' : RAMCfg numRegs} (hS : SSt w K S tot rcPos rcCnt c)
    (hq : c'.queries = K.q0) (hm : c'.data.mem = c.data.mem)
    (hFp : c'.data.regs regFp = K.fp) (hHp : c'.data.regs regHp = K.hp0)
    (hW : c'.data.regs xW = w) (hM : c'.data.regs xMask = 2 ^ w - 1)
    (hxA : c'.data.regs xA = K.a_g) (hxS : c'.data.regs xS = S') :
    SSt w K S' tot rcPos rcCnt c' :=
  scanSt_upd hS hq hFp hHp hW hM hxA hxS (fun z _ _ _ _ _ _ _ => congrFun hm z)
    ((congrFun hm _).trans hS.2.2.2.2.2.2.2.2.2.2.1)
    ((congrFun hm _).trans hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    ((congrFun hm _).trans hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private theorem scanSt_of_upd3 {K : ScanCtx} {S S' tot tot' rcPos rcCnt : Nat}
    {c c' : RAMCfg numRegs} (hS : SSt w K S tot rcPos rcCnt c)
    (hq : c'.queries = K.q0) (hm : c'.data.mem = Function.update c.data.mem (K.hp0 + 3) tot')
    (hFp : c'.data.regs regFp = K.fp) (hHp : c'.data.regs regHp = K.hp0)
    (hW : c'.data.regs xW = w) (hM : c'.data.regs xMask = 2 ^ w - 1)
    (hxA : c'.data.regs xA = K.a_g) (hxS : c'.data.regs xS = S') :
    SSt w K S' tot' rcPos rcCnt c' :=
  scanSt_upd hS hq hFp hHp hW hM hxA hxS
    (fun z _ _ h3 _ _ _ _ => by rw [hm, Function.update_of_ne h3])
    (by rw [hm, Function.update_self])
    (by rw [hm, Function.update_of_ne (by omega)]; exact hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [hm, Function.update_of_ne (by omega)]; exact hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private theorem aStr {code : List (RAMInstr numRegs)} {o l : Nat} {Pre Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o code) (hsafe : ∀ c, Pre c → SafeAll w code c) (hpost : ∀ c, Pre c → Post (execs code c))
    (hl : code.length = l := by first | rfl | simp [ldScr, stScr, constByte, const32, const256, const768000, addTot, maskLoad32E, pro1aCode, pro1bCode, pro4Code, pendBobArm, copyScrBody]) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c' => Post c') l :=
  ⟨execs code, DetB.len_eq ((det_straight code o hb).mono' (fun c h => hsafe c h) (fun c _ h _ => hpost c h) (by rw [hl])) hl⟩

private theorem scanSt_avoid_upd {code : List (RAMInstr numRegs)} {K : ScanCtx} {S S' tot tot' rcPos rcPos' rcCnt rcCnt' : Nat}
    {c : RAMCfg numRegs} (hS : SSt w K S tot rcPos rcCnt c)
    (hav : AvoidRegs [regFp, regHp, xW, xMask, xA] code = true)
    (hxS : (execs code c).data.regs xS = S')
    (hkeep : ∀ z, z < K.hp0 + 16 → z ≠ K.hp0 → z ≠ K.hp0 + 3 → z ≠ K.hp0 + 6 → z ≠ K.hp0 + 7 →
      z ≠ K.hp0 + 8 → z ≠ K.hp0 + 15 → (execs code c).data.mem z = c.data.mem z)
    (hm3 : (execs code c).data.mem (K.hp0 + 3) = tot') (hm6 : (execs code c).data.mem (K.hp0 + 6) = rcPos')
    (hm15 : (execs code c).data.mem (K.hp0 + 15) = rcCnt') :
    SSt w K S' tot' rcPos' rcCnt' (execs code c) :=
  let h := execs_avoidRegs [regFp, regHp, xW, xMask, xA] code c hav
  scanSt_upd hS ((execs_queries code c).trans hS.1)
    ((h regFp (by decide)).trans hS.2.1) ((h regHp (by decide)).trans hS.2.2.1)
    ((h xW (by decide)).trans hS.2.2.2.1) ((h xMask (by decide)).trans hS.2.2.2.2.1)
    ((h xA (by decide)).trans hS.2.2.2.2.2.1) hxS hkeep hm3 hm6 hm15

private theorem scanSt_avoid_noStore {code : List (RAMInstr numRegs)} {K : ScanCtx} {S S' tot rcPos rcCnt : Nat}
    {c : RAMCfg numRegs} (hS : SSt w K S tot rcPos rcCnt c)
    (hns : NoStore code = true) (hav : AvoidRegs [regFp, regHp, xW, xMask, xA] code = true)
    (hxS : (execs code c).data.regs xS = S') :
    SSt w K S' tot rcPos rcCnt (execs code c) :=
  let h := execs_avoidRegs [regFp, regHp, xW, xMask, xA] code c hav
  scanSt_of_mem_eq hS ((execs_queries code c).trans hS.1) (execs_noStore code c hns)
    ((h regFp (by decide)).trans hS.2.1) ((h regHp (by decide)).trans hS.2.2.1)
    ((h xW (by decide)).trans hS.2.2.2.1) ((h xMask (by decide)).trans hS.2.2.2.2.1)
    ((h xA (by decide)).trans hS.2.2.2.2.2.1) hxS

private theorem scanSt_avoid_upd3 {code : List (RAMInstr numRegs)} {K : ScanCtx} {S S' tot tot' rcPos rcCnt : Nat}
    {c : RAMCfg numRegs} (hS : SSt w K S tot rcPos rcCnt c)
    (hav : AvoidRegs [regFp, regHp, xW, xMask, xA] code = true)
    (hm : (execs code c).data.mem = Function.update c.data.mem (K.hp0 + 3) tot')
    (hxS : (execs code c).data.regs xS = S') :
    SSt w K S' tot' rcPos rcCnt (execs code c) :=
  let h := execs_avoidRegs [regFp, regHp, xW, xMask, xA] code c hav
  scanSt_of_upd3 hS ((execs_queries code c).trans hS.1) hm
    ((h regFp (by decide)).trans hS.2.1) ((h regHp (by decide)).trans hS.2.2.1)
    ((h xW (by decide)).trans hS.2.2.2.1) ((h xMask (by decide)).trans hS.2.2.2.2.1)
    ((h xA (by decide)).trans hS.2.2.2.2.2.1) hxS

private theorem scanSt_avoid_upd8 {code : List (RAMInstr numRegs)} {K : ScanCtx} {S tot rcPos rcCnt v8 S_rcs : Nat}
    {rcs : List ReceiverChain} {c : RAMCfg numRegs} (hS : SSt w K S tot rcPos rcCnt c)
    (hrc : RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs)
    (hav : AvoidRegs [regFp, regHp, xW, xMask, xA, xS] code = true)
    (hm : (execs code c).data.mem = Function.update c.data.mem (K.hp0 + 8) v8) :
    SSt w K S tot rcPos rcCnt (execs code c) ∧ (execs code c).data.mem (K.hp0 + 8) = v8 ∧
      RcTableAt (execs code c).data.mem (K.hp0 + 16) S_rcs rcs :=
  let h := execs_avoidRegs [regFp, regHp, xW, xMask, xA, xS] code c hav
  ⟨scanSt_upd hS ((execs_queries code c).trans hS.1)
      ((h regFp (by decide)).trans hS.2.1) ((h regHp (by decide)).trans hS.2.2.1)
      ((h xW (by decide)).trans hS.2.2.2.1) ((h xMask (by decide)).trans hS.2.2.2.2.1)
      ((h xA (by decide)).trans hS.2.2.2.2.2.1) ((h xS (by decide)).trans hS.2.2.2.2.2.2.1)
      (fun _ _ _ _ _ _ h8 _ => by rw [hm, Function.update_of_ne h8])
      (by rw [hm, Function.update_of_ne (by omega)]; exact hS.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hm, Function.update_of_ne (by omega)]; exact hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hm, Function.update_of_ne (by omega)]; exact hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2),
   by rw [hm, Function.update_self],
   hrc.ext (K.hp0 + 16) S_rcs rcs (fun _ hx1 _ => by rw [hm, Function.update_of_ne (by omega)])⟩

private theorem bRegs_avoid {code : List (RAMInstr numRegs)} {K : ScanCtx} {m m' : Nat → Nat} {S : Nat}
    {c : RAMCfg numRegs} (hB : BRegs w K m S c)
    (hav : AvoidRegs [regFp, regHp, xW, xMask, xS] code = true) (hm : (execs code c).data.mem = m') :
    BRegs w K m' S (execs code c) :=
  let h := execs_avoidRegs [regFp, regHp, xW, xMask, xS] code c hav
  ⟨(execs_queries code c).trans hB.1, hm, (h regFp (by decide)).trans hB.2.2.1,
   (h regHp (by decide)).trans hB.2.2.2.1, (h xW (by decide)).trans hB.2.2.2.2.1,
   (h xMask (by decide)).trans hB.2.2.2.2.2.1, (h xS (by decide)).trans hB.2.2.2.2.2.2⟩

private theorem liftQEx {o l t : Nat}
    {Pre Pre' Post : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : ∃ g, DetB (spec := spec) w M p o l Pre g Q t)
    (hPre : ∀ c, Pre' c → Pre c)
    (hPost : ∀ c c', Pre' c → Q c c' → Post c') :
    ∃ g, DetB (spec := spec) w M p o l Pre' g (fun _ c' => Post c') t :=
  let ⟨_, hg⟩ := h; detLiftEx hg hPre hPost

private theorem scan_rdBit_det (o : Nat) (hb : BlockAt p o rdBitCode)
    (K : ScanCtx) (S tot rcPos rcCnt : Nat) (b : Bool)
    (hw : 64 ≤ w) (hfp : Fits w K.hp0) (hfS : Fits w S) (hsl : SliceAt w K.m0 K.a_g K.hp0 S [b]) :
    DetB (spec := spec) w M p o 9 (SSt w K S tot rcPos rcCnt) (execs rdBitCode)
      (fun c c' => SSt w K S tot rcPos rcCnt c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs u3 = b.toNat ∧ c'.data.regs u4 = 0 ∧
        ∀ i : Fin numRegs, i.val < 11 → c'.data.regs i = c.data.regs i) 9 :=
  (rdBit_det (spec := spec) (M := M) o hb K.a_g S hw (hsl.fits_addr0 (by simp) hfp) hfS).mono'
    (fun _ hS => ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1⟩)
    (fun _ _ hS ⟨hq1, hm1, hK1, hu3, hu4⟩ =>
      ⟨scanSt_of_mem_eq hS (hq1.trans hS.1) hm1
        ((hK1 regFp (by decide)).trans hS.2.1) ((hK1 regHp (by decide)).trans hS.2.2.1)
        ((hK1 xW (by decide)).trans hS.2.2.2.1) ((hK1 xMask (by decide)).trans hS.2.2.2.2.1)
        ((hK1 xA (by decide)).trans hS.2.2.2.2.2.1) ((hK1 xS (by decide)).trans hS.2.2.2.2.2.2.1),
       hm1, hu3.trans (rdBit_of_slice (hsl.ext_mem hS.2.2.2.2.2.2.2.1)), hu4, hK1⟩) le_rfl

private theorem scan_rdBitInc_det (o : Nat)
    (hb : BlockAt p o (rdBitCode ++ [.const u5 1, .bin .add xS xS u5]))
    (K : ScanCtx) (S tot rcPos rcCnt : Nat) (b : Bool)
    (hw : 64 ≤ w) (hfp : Fits w K.hp0) (hfS1 : Fits w (S + 1)) (hsl : SliceAt w K.m0 K.a_g K.hp0 S [b]) :
    ∃ g, DetB (spec := spec) w M p o 11 (SSt w K S tot rcPos rcCnt) g
      (fun c c' => SSt w K (S + 1) tot rcPos rcCnt c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs u3 = b.toNat ∧ c'.data.regs u4 = 0) 11 := by
  obtain ⟨hbR, hbI⟩ := blkSplit (oB := o + 9) hb (by simp)
  have hR := scan_rdBit_det (spec := spec) (M := M) o hbR K S tot rcPos rcCnt b hw hfp (fits_mono hfS1 (by omega)) hsl
  have hI : DetB (spec := spec) w M p (o + 9) 2
      (fun c1 => SSt w K S tot rcPos rcCnt c1 ∧ c1.data.regs u3 = b.toNat ∧ c1.data.regs u4 = 0)
      (execs [.const u5 1, .bin .add xS xS u5])
      (fun c1 c2 => SSt w K (S + 1) tot rcPos rcCnt c2 ∧
        c2.data.mem = c1.data.mem ∧ c2.data.regs u3 = b.toNat ∧ c2.data.regs u4 = 0) 2 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 9) hbI).mono'
      (fun _ ⟨hS, _, _⟩ => by det_simp [hS.2.2.2.2.2.2.1]; exact ⟨fits_64 hw (by decide), hfS1⟩)
      (fun _ _ ⟨hS, hu3, hu4⟩ _ =>
        ⟨scanSt_avoid_noStore hS (by rfl) (by rfl) (by det_simp [hS.2.2.2.2.2.2.1]),
         rfl, by det_simp [hu3], by det_simp [hu4]⟩) le_rfl
  exact ⟨_, (DetB.len_eq (len' := 11) (det_seq hR hI (fun _ _ _ h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩)) rfl).mono'
    (fun _ h => h) (fun _ _ _ ⟨⟨_, hm1, _⟩, hS2, hm2, hu3, hu4⟩ => ⟨hS2, hm2.trans hm1, hu3, hu4⟩) le_rfl⟩

private theorem scan_pureLen_det {o l t q0 u res : Nat}
    (h : ∀ (mc : Nat → Nat) (rs : Fin numRegs → Nat), ∃ g, DetB (spec := spec) w M p o l
      (fun c => c.queries = q0 ∧ c.data.mem = mc ∧ c.data.regs xA = u ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = rs i) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.mem = mc ∧ c'.data.regs u3 = res ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = rs i) t) :
    ∃ g, DetB (spec := spec) w M p o l
      (fun c => c.queries = q0 ∧ c.data.regs xA = u) g
      (fun c c' => c'.queries = q0 ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = res ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) t :=
  det_param' _ (fun c => (c.data.mem, c.data.regs))
    (fun ⟨mc, rs⟩ c => (c.queries = q0 ∧ c.data.regs xA = u) ∧ c.data.mem = mc ∧ c.data.regs = rs)
    _ (fun _ hc => ⟨hc, rfl, rfl⟩) fun ⟨mc, rs⟩ =>
    let ⟨g, hg⟩ := h mc rs
    ⟨g, hg.mono' (fun _ ⟨⟨hq, hxA⟩, hmc, hrs⟩ => ⟨hq, hmc, hxA, fun i _ _ => congrFun hrs i⟩)
      (fun _ _ ⟨_, hmc0, hrs0⟩ ⟨hq, hmc', hu3, hrs'⟩ =>
        ⟨hq, hmc'.trans hmc0.symm, hu3, fun i hi hne => (hrs' i hi hne).trans (congrFun hrs0 i).symm⟩) le_rfl⟩

private theorem scan_u32_det (o : Nat) (hb : BlockAt p o (u32FldLenCode o))
    (u q0 : Nat) (hw : 64 ≤ w) (hu : u < 2 ^ 32) :
    ∃ g, DetB (spec := spec) w M p o 16
      (fun c => c.queries = q0 ∧ c.data.regs xA = u) g
      (fun c c' => c'.queries = q0 ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = u32FldLen u ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 75 :=
  scan_pureLen_det fun mc rs => u32FldLen_det (spec := spec) (M := M) o hb u mc rs q0 hw hu

private theorem scan_i32_det (o : Nat) (hb : BlockAt p o (i32FldLenCode o))
    (u q0 : Nat) (hw : 64 ≤ w) (hu : u < 2 ^ 32) :
    ∃ g, DetB (spec := spec) w M p o 27
      (fun c => c.queries = q0 ∧ c.data.regs xA = u) g
      (fun c c' => c'.queries = q0 ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = i32FldLen u ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 90 :=
  scan_pureLen_det fun mc rs => i32FldLen_det (spec := spec) (M := M) o hb u mc rs q0 hw hu

private theorem scan_leb_det (o : Nat) (hb : BlockAt p o (lebLenCode o))
    (n q0 : Nat) (hw : 64 ≤ w) (hn : n < 2 ^ 64) :
    ∃ g, DetB (spec := spec) w M p o 10
      (fun c => c.queries = q0 ∧ c.data.regs xA = n) g
      (fun c c' => c'.queries = q0 ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = lebLen n ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 65 :=
  scan_pureLen_det fun mc rs => lebLen_det (spec := spec) (M := M) o hb n mc rs q0 hw hn

private theorem bRegs_pureLen {o l t u res S vF : Nat} {K : ScanCtx} {m : Nat → Nat}
    (h : ∃ g, DetB (spec := spec) w M p o l (fun c => c.queries = K.q0 ∧ c.data.regs xA = u) g
      (fun c c' => c'.queries = K.q0 ∧ c'.data.mem = c.data.mem ∧ c'.data.regs u3 = res ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) t) :
    ∃ g, DetB (spec := spec) w M p o l (fun c => BRegs w K m S c ∧ c.data.regs xF = vF ∧ c.data.regs xA = u) g
      (fun _ c' => BRegs w K m S c' ∧ c'.data.regs xF = vF ∧ c'.data.regs u3 = res) t :=
  liftQEx h (fun _ ⟨⟨hq, _⟩, _, hxA⟩ => ⟨hq, hxA⟩)
    (fun _ _ ⟨⟨_, hm, hFp, hHp, hW, hM, hxS⟩, hxF, _⟩ ⟨hq', hm', hu3', hK⟩ =>
      ⟨⟨hq', hm'.trans hm, (hK regFp (by decide) (by decide)).trans hFp,
        (hK regHp (by decide) (by decide)).trans hHp, (hK xW (by decide) (by decide)).trans hW,
        (hK xMask (by decide) (by decide)).trans hM, (hK xS (by decide) (by decide)).trans hxS⟩,
       (hK xF (by decide) (by decide)).trans hxF, hu3'⟩)

private theorem scan_rd32_u32Len_det (o : Nat)
    (hb : BlockAt p o (rdKCode 4 8 ++ const32 u5 ++ [.bin .add xS xS u5, .copy xA u3] ++
      u32FldLenCode (o + 33)))
    (a_g S hp0 q0 : Nat) (m0 : Nat → Nat) (v : BitVec 32)
    (hw : 64 ≤ w) (hfp : Fits w hp0) (hfS32 : Fits w (S + 32))
    (hsl : SliceAt w m0 a_g hp0 S (BitCodec.encode v)) :
    ∃ g, DetB (spec := spec) w M p o 49
      (fun c => c.queries = q0 ∧ c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a_g ∧ c.data.regs xS = S ∧ ∀ x, x < hp0 → c.data.mem x = m0 x) g
      (fun c c' => c'.queries = q0 ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = u32FldLen v.toNat ∧ c'.data.regs xS = S + 32 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xS → c'.data.regs i = c.data.regs i)
      108 := by
  obtain ⟨hbR, hbm⟩ := blockAt_split (o + 27) (a := rdKCode 4 8)
    (b := (const32 u5 ++ [.bin .add xS xS u5, .copy xA u3]) ++ u32FldLenCode (o + 33))
    hb (by simp only [List.append_assoc])
  obtain ⟨hbA, hbU⟩ := blkSplit (oB := o + 33) hbm (by simp)
  have hR := (rdK_det (spec := spec) (M := M) o 4 8 hbR a_g S hw (by decide) (by decide) (by decide)
    (hsl.fits_addr1 (by rw [encode_bv_length]; decide) hfp) (fits_mono hfS32 (by omega))).mono'
    (Pre' := fun c => c.queries = q0 ∧ c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
      c.data.regs xA = a_g ∧ c.data.regs xS = S ∧ ∀ x, x < hp0 → c.data.mem x = m0 x)
    (Q' := fun c c1 => c1.queries = q0 ∧ c1.data.mem = c.data.mem ∧ c1.data.regs xS = S ∧
      c1.data.regs u3 = v.toNat ∧ ∀ i : Fin numRegs, i.val < 11 → c1.data.regs i = c.data.regs i)
    (fun _ hc => ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
    (fun _ _ ⟨hq, _, _, _, hxS, hlo⟩ ⟨hq1, hm1, hK1, hu3⟩ =>
      ⟨hq1.trans hq, hm1, (hK1 xS (by decide)).trans hxS,
       hu3.trans (rd32_of_slice hw v (hsl.ext_mem hlo)), hK1⟩) le_rfl
  have hA : DetB (spec := spec) w M p (o + 27) 6
      (fun c1 => c1.queries = q0 ∧ c1.data.regs xS = S ∧ c1.data.regs u3 = v.toNat)
      (execs (const32 u5 ++ [.bin .add xS xS u5, .copy xA u3]))
      (fun c1 c2 => c2.queries = q0 ∧ c2.data.mem = c1.data.mem ∧ c2.data.regs xA = v.toNat ∧
        c2.data.regs xS = S + 32 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xS → c2.data.regs i = c1.data.regs i) 6 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 27) hbA).mono'
      (fun _ ⟨_, hxS, _⟩ => by
        det_simp [const32, hxS]
        exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by decide),
          fits_64 hw (by decide), hfS32⟩)
      (fun _ _ ⟨hq, hxS, hu3⟩ _ =>
        ⟨by simp [const32, hq], rfl, by det_simp [const32, hu3],
         by det_simp [const32, hxS], fun i hi hA hS => by
          have h15 : i ≠ u5 := fun h => by subst h; simp at hi
          simp +decide [const32, execs_cons, execs_nil, exec, set_regs, hA, hS, h15]⟩) le_rfl
  obtain ⟨gU, hgU⟩ := scan_u32_det (spec := spec) (M := M) (o + 33) hbU v.toNat q0 hw v.isLt
  have s01 := DetB.len_eq (len' := 33) (det_seq hR hA (fun _ _ _ ⟨hq, _, hxS, hu3, _⟩ => ⟨hq, hxS, hu3⟩)) rfl
  exact ⟨_, (DetB.len_eq (len' := 49) (det_seq s01 hgU (fun _ _ _ ⟨_, hq, _, hxA, _, _⟩ => ⟨hq, hxA⟩)) rfl).mono'
    (fun _ h => h)
    (fun _ _ _ ⟨⟨⟨_, hm1, _, _, hK1⟩, _, hm2, _, hxS2, hK2⟩, hq3, hm3, hu3, hK3⟩ =>
      ⟨hq3, hm3.trans (hm2.trans hm1), hu3, (hK3 xS (by decide) (by decide)).trans hxS2,
       fun i hi hA hS => (hK3 i hi hA).trans ((hK2 i hi hA hS).trans (hK1 i hi))⟩) (by omega)⟩

private theorem constByte_val (B : BitVec 8) :
    (B.toNat / 16) <<< 4 + B.toNat % 16 = B.toNat := by
  rw [Nat.shiftLeft_eq]; omega

private theorem scan_addByteTot_det (o : Nat) (B : BitVec 8)
    (hb : BlockAt p o (constByte u2 B ++ [.bin .add u3 u3 u2] ++ addTot u3 ++ ldScr 1 xA))
    (K : ScanCtx) (S' tot rcPos rcCnt u : Nat)
    (hw : 64 ≤ w) (hfh : Fits w (K.hp0 + 20)) (hu : u ≤ 11) (htot : Fits w (tot + (u + B.toNat))) :
    DetB (spec := spec) w M p o 16
      (fun c => SCarry w K S' tot rcPos rcCnt c ∧ c.data.regs u3 = u)
      (execs (constByte u2 B ++ [.bin .add u3 u3 u2] ++ addTot u3 ++ ldScr 1 xA))
      (fun c c' => SSt w K S' (tot + (u + B.toNat)) rcPos rcCnt c' ∧
        c'.data.mem = Function.update c.data.mem (K.hp0 + 3) (tot + (u + B.toNat))) 16 := by
  have hB := B.isLt
  have hsh : (B.toNat / 16) <<< 4 = 16 * (B.toNat / 16) := by rw [Nat.shiftLeft_eq]; omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb).mono'
    (fun c ⟨⟨c0, hS0, _, hm0, hK⟩, hu3⟩ => by
      have hHp := (hK regHp (by decide) (by decide)).trans hS0.2.2.1
      have hm3 : c.data.mem (K.hp0 + 3) = tot := (congrFun hm0 _).trans hS0.2.2.2.2.2.2.2.2.2.2.1
      det_simp [constByte, addTot, ldScr, stScr, constByte_val, hHp, hm3, hu3]
      exact ⟨fits_64 hw (by omega), fits_64 hw (by decide), fits_64 hw (by rw [hsh]; omega),
        fits_64 hw (by omega), fits_64 hw (by omega), fits_64 hw (by omega),
        fits_64 hw (by decide), fits_mono hfh (by omega), htot,
        fits_64 hw (by decide), fits_mono hfh (by omega),
        fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
    (fun c _ ⟨⟨c0, hS0, hq, hm0, hK⟩, hu3⟩ _ => by
      have hHp := (hK regHp (by decide) (by decide)).trans hS0.2.2.1
      have hm1 : c.data.mem (K.hp0 + 1) = K.a_g := (congrFun hm0 _).trans hS0.2.2.2.2.2.2.2.2.1
      have hm3 : c.data.mem (K.hp0 + 3) = tot := (congrFun hm0 _).trans hS0.2.2.2.2.2.2.2.2.2.2.1
      let code := constByte u2 B ++ [.bin .add u3 u3 u2] ++ addTot u3 ++ ldScr 1 xA
      have hmem : (execs code c).data.mem = Function.update c.data.mem (K.hp0 + 3) (tot + (u + B.toNat)) := by
        det_simp [code, constByte, addTot, ldScr, stScr, constByte_val, hHp, hm3, hu3]
      have hav := execs_avoidRegs [regFp, regHp, xW, xMask, xS] code c (by rfl)
      exact ⟨scanSt_of_upd3 hS0 ((execs_queries code c).trans hq) (hmem.trans (by rw [hm0]))
        ((hav regFp (by decide)).trans ((hK regFp (by decide) (by decide)).trans hS0.2.1))
        ((hav regHp (by decide)).trans hHp)
        ((hav xW (by decide)).trans ((hK xW (by decide) (by decide)).trans hS0.2.2.2.1))
        ((hav xMask (by decide)).trans ((hK xMask (by decide) (by decide)).trans hS0.2.2.2.2.1))
        (by det_simp [code, constByte, addTot, ldScr, stScr, hHp, show K.hp0 + 1 ≠ K.hp0 + 3 by omega, hm1])
        ((hav xS (by decide)).trans ((hK xS (by decide) (by decide)).trans hS0.2.2.2.2.2.2.1)), hmem⟩) le_rfl

private theorem scan_rd32_addByteTot_det (o : Nat) (B : BitVec 8)
    (hb : BlockAt p o (rdKCode 4 8 ++ const32 u5 ++ [.bin .add xS xS u5, .copy xA u3] ++
      u32FldLenCode (o + 33) ++ constByte u2 B ++ [.bin .add u3 u3 u2] ++ addTot u3 ++ ldScr 1 xA))
    (K : ScanCtx) (S tot rcPos rcCnt : Nat) (v : BitVec 32)
    (hw : 64 ≤ w) (hfh : Fits w (K.hp0 + 20)) (hfS32 : Fits w (S + 32))
    (htot : Fits w (tot + (u32FldLen v.toNat + B.toNat)))
    (hsl : SliceAt w K.m0 K.a_g K.hp0 S (BitCodec.encode v)) :
    ∃ g, DetB (spec := spec) w M p o 65 (SSt w K S tot rcPos rcCnt) g
      (fun _ c' => SSt w K (S + 32) (tot + (u32FldLen v.toNat + B.toNat)) rcPos rcCnt c') 124 := by
  obtain ⟨hb1, hb2⟩ := blockAt_split (o + 49)
    (a := rdKCode 4 8 ++ const32 u5 ++ [.bin .add xS xS u5, .copy xA u3] ++ u32FldLenCode (o + 33))
    (b := constByte u2 B ++ [.bin .add u3 u3 u2] ++ addTot u3 ++ ldScr 1 xA)
    hb (by simp only [List.append_assoc])
  have h1 := scan_rd32_u32Len_det (spec := spec) (M := M) o hb1 K.a_g S K.hp0 K.q0 K.m0 v hw
    (fits_mono hfh (by omega)) hfS32 hsl
  have hu32 : u32FldLen v.toNat ≤ 6 := by
    unfold u32FldLen; split_ifs; · omega
    · have := lebLen_u32 v.isLt; omega
  have h2 := scan_addByteTot_det (spec := spec) (M := M) (o + 49) B hb2 K (S + 32)
    tot rcPos rcCnt (u32FldLen v.toNat) hw hfh (by omega) htot
  obtain ⟨g1, hg1⟩ := h1
  refine ⟨_, (DetB.len_eq (len' := 65) (det_seq
    (hg1.mono' (Pre' := SSt w K S tot rcPos rcCnt)
      (Q' := fun _ c' => SCarry w K (S + 32) tot rcPos rcCnt c' ∧ c'.data.regs u3 = u32FldLen v.toNat)
      (fun _ hS => ⟨hS.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩)
      (fun c c' hS ⟨hq, hm, hu3, hxS, hK⟩ =>
        ⟨⟨{ c with data := { c.data with regs := Function.update c.data.regs xS (S + 32) } },
          scanSt_of_mem_eq hS hS.1 rfl
            (by simp [Function.update_of_ne (by decide : regFp ≠ xS), hS.2.1])
            (by simp [Function.update_of_ne (by decide : regHp ≠ xS), hS.2.2.1])
            (by simp [hS.2.2.2.1]) (by simp [hS.2.2.2.2.1]) (by simp [hS.2.2.2.2.2.1]) (by simp),
          hq, hm, fun i hi hA => by
            by_cases hS' : i = xS
            · subst hS'; simpa using hxS
            · simp only [Function.update_of_ne hS']; exact hK i hi hA hS'⟩, hu3⟩) le_rfl)
    h2 (fun _ _ _ h => h)) rfl).mono' (fun _ h => h) (fun _ _ _ ⟨_, h, _⟩ => h) (by omega)⟩

private theorem scan_scan1Bytes_det (o : Nat) (hb : BlockAt p o (scan1BytesCode o))
    (a S0 hp0 q0 : Nat) (m0 : Nat → Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfp : Fits w hp0) (hsl : SliceAt w m0 a hp0 S0 (fl bs ++ [false])) :
    ∃ g, DetB (spec := spec) w M p o 27
      (fun c => c.queries = q0 ∧ c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a ∧ c.data.regs xS = S0 ∧ ∀ x, x < hp0 → c.data.mem x = m0 x) g
      (fun c c' => c'.queries = q0 ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xS = S0 + 9 * bs.length + 1 ∧ c'.data.regs xE = bs.length ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xE → c'.data.regs i = c.data.regs i)
    (15 * bs.length + 13) :=
  det_param' _ (fun c => (c.data.mem, c.data.regs))
    (fun ⟨mc, rs⟩ c => (c.queries = q0 ∧ c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
      c.data.regs xA = a ∧ c.data.regs xS = S0 ∧ ∀ x, x < hp0 → c.data.mem x = m0 x) ∧
      c.data.mem = mc ∧ c.data.regs = rs)
    _ (fun _ hc => ⟨hc, rfl, rfl⟩) fun ⟨mc, rs⟩ =>
    by
      by_cases hlo : ∀ x, x < hp0 → mc x = m0 x
      swap
      · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) o 27 (15 * bs.length + 13) id
          (fun _ _ => False)).mono' (fun _ ⟨hc, hm, _⟩ => hlo (hm ▸ hc.2.2.2.2.2)) (fun _ _ _ h => h.elim) le_rfl⟩
      have hsl' := hsl.ext_mem hlo
      obtain ⟨g, hg⟩ := scan1Bytes_det (spec := spec) (M := M) o hb a S0 bs mc rs q0 hw
        (fun i hi => hsl'.2.2 i (by simpa [fl_length] using hi))
        (by simpa [fl_length, Nat.add_assoc] using hsl'.1)
        (fits_mono hfp (le_of_lt (hsl'.2.1 (S0 + 9 * bs.length) (by simp [fl_length]))))
      exact ⟨g, hg.mono' (fun _ ⟨hc, hmc, hrc⟩ => ⟨hc.1, hmc, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
          fun i _ _ _ => congrFun hrc i⟩)
        (fun _ _ ⟨_, hmc0, hrc0⟩ ⟨hq, hmc', hxS, hxE, hK⟩ =>
          ⟨hq, hmc'.trans hmc0.symm, hxS, hxE, fun i hi hS hE => (hK i hi hS hE).trans (congrFun hrc0 i).symm⟩) le_rfl⟩

private theorem scan_maskLeb_det (o : Nat)
    (hb : BlockAt p o (maskMod64XACode ++ lebLenCode (o + 9))) (n q0 : Nat) (hw : 64 ≤ w) :
    ∃ g, DetB (spec := spec) w M p o 19
      (fun c => c.queries = q0 ∧ c.data.regs xA = n) g
      (fun c c' => c'.queries = q0 ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = lebLen (n % 2 ^ 64) ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i) 74 := by
  obtain ⟨hbM, hbL⟩ := blkSplit (oB := o + 9) hb (by simp)
  have hM := (maskMod64XA_det (spec := spec) (M := M) o hbM hw).mono'
    (Pre' := fun c => c.queries = q0 ∧ c.data.regs xA = n)
    (Q' := fun c c1 => c1.queries = q0 ∧ c1.data.mem = c.data.mem ∧ c1.data.regs xA = n % 2 ^ 64 ∧
      ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c1.data.regs i = c.data.regs i)
    (fun _ _ => trivial) (fun _ _ ⟨hq, hxA⟩ ⟨hq1, hm1, hxA1, hK1⟩ => ⟨hq1.trans hq, hm1, hxA ▸ hxA1, hK1⟩) le_rfl
  obtain ⟨gL, hgL⟩ := scan_leb_det (spec := spec) (M := M) (o + 9) hbL (n % 2 ^ 64) q0 hw (Nat.mod_lt _ (by positivity))
  exact ⟨_, (DetB.len_eq (len' := 19) (det_seq hM hgL (fun _ _ _ h => ⟨h.1, h.2.2.1⟩)) rfl).mono'
    (fun _ h => h) (fun _ _ _ ⟨⟨_, hm1, _, hK1⟩, hq2, hm2, hu3, hK2⟩ =>
      ⟨hq2, hm2.trans hm1, hu3, fun i hi hne => (hK2 i hi hne).trans (hK1 i hi hne)⟩) le_rfl⟩

private theorem mask32_const_eq :
    1 <<< (4 + 4 + (4 + 4) + (4 + 4 + (4 + 4))) - 1 = 2 ^ 32 - 1 := by decide
private theorem shl_32_sub_1 : (1 : Nat) <<< 32 - 1 = 4294967295 := by decide
private theorem and_4294967295 (x : Nat) : x &&& 4294967295 = x % 2 ^ 32 := and_two_pow_sub_one x 32
private theorem constByte_eval (x : Nat) : x <<< 4 = 16 * x := by rw [Nat.shiftLeft_eq]; omega

private abbrev ProBase (w fp hp0 : Nat) (m0 : Nat → Nat) (q0 xFv : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp0 ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xF = xFv ∧
  (∀ x, x < hp0 → c.data.mem x = m0 x)

private theorem proBase_avoid {code : List (RAMInstr numRegs)} {fp hp0 q0 xFv xFv' : Nat} {m0 : Nat → Nat}
    {c : RAMCfg numRegs} (hP : ProBase w fp hp0 m0 q0 xFv c)
    (hav : AvoidRegs [regFp, regHp, xW, xMask] code = true)
    (hxF : (execs code c).data.regs xF = xFv')
    (hlo : ∀ x, x < hp0 → (execs code c).data.mem x = m0 x) :
    ProBase w fp hp0 m0 q0 xFv' (execs code c) :=
  let h := execs_avoidRegs [regFp, regHp, xW, xMask] code c hav
  ⟨(execs_queries code c).trans hP.1, (h regFp (by decide)).trans hP.2.1,
   (h regHp (by decide)).trans hP.2.2.1, (h xW (by decide)).trans hP.2.2.2.1,
   (h xMask (by decide)).trans hP.2.2.2.2.1, hxF, hlo⟩

private abbrev ProS1 (w fp hp0 : Nat) (m0 : Nat → Nat) (q0 xFv a_g : Nat) (isB : Bool)
    (regA regB bobR : Nat) (c : RAMCfg numRegs) : Prop :=
  ProBase w fp hp0 m0 q0 xFv c ∧ c.data.mem (hp0 + 1) = a_g ∧ c.data.mem (hp0 + 2) = isB.toNat ∧
  c.data.mem (hp0 + 9) = (if isB then bobR else regB) ∧ c.data.mem (hp0 + 10) = (if isB then regB else regA)

private abbrev ProS3 (w fp hp0 : Nat) (m0 : Nat → Nat) (q0 xFv a_g : Nat) (isB : Bool)
    (regA regB bobR pEk spkU : Nat) (opkOpt : Option Nat) (c : RAMCfg numRegs) : Prop :=
  ProS1 w fp hp0 m0 q0 xFv a_g isB regA regB bobR c ∧ c.data.mem (hp0 + 4) = pEk ∧
  c.data.mem (hp0 + 11) = spkU ∧ c.data.mem (hp0 + 12) = (if opkOpt.isSome then 1 else 0) ∧
  c.data.mem (hp0 + 13) = opkOpt.getD 0

set_option linter.unusedSimpArgs false in
private theorem pro0_1_det (dst o : Nat)
    (hb_pro0 : BlockAt p o (pro0Code w dst)) (hb1a : BlockAt p (o + 32) pro1aCode) (hb1b : BlockAt p (o + 60) pro1bCode)
    (fp hp0 hb0 f0 q0 : Nat) (m0 : Nat → Nat) (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek kem : List (BitVec 8)) (g : GhostState Bytes) (hw : 64 ≤ w) (hdst_fit : Fits w dst)
    (hL : RecordLayout w fp hp0 hb0 dst m0 regA regB bobR spkU pqspkU opkOpt ek kem g) (hfh : Fits w (hp0 + 20)) :
    ∃ g01, DetB (spec := spec) w M p o 88 (ProPre fp hp0 m0 q0 f0) g01
      (fun _ c' => ProS1 w fp hp0 m0 q0 (rL2 m0 fp dst) (rGhost m0 fp dst + 1) (partyToBool g.party) regA regB bobR c') 88 := by
  have hw0 : 0 < w := by omega
  have hw1 : 1 ≤ w := by omega
  have hfp_fit : Fits w hp0 := fits_mono hfh (by omega)
  set a_g := rGhost m0 fp dst + 1; set isB := partyToBool g.party
  have hsl_party : SliceAt w m0 a_g hp0 0 [isB] := by
    have hg := SliceAt.of_blob hw0 hL.bGhost hL.fGhost; rw [encode_ghostState_eq] at hg; exact hg.left
  have hpGhost_lt : rGhost m0 fp dst < hp0 := by have := hL.bGhost.2.2.1; omega
  let cP0 : List (RAMInstr numRegs) :=
    [.const u1 1, .const xW w, .bin .sub xMask xW u1, .bin .shiftLeft u2 u1 xMask,
      .bin .sub xMask u2 u1, .bin .add xMask u2 xMask] ++ ldArgX dst ++
      [.const u5 1, .bin .add u1 xF u5, .load xA u1, .bin .add xA xA u5] ++ stScr 1 xA ++ [.const xS 0]
  obtain ⟨hb0_pre, hb0_mid⟩ := blockAt_split (o + 19) (a := cP0)
    (b := rdBitCode ++ (stScr 2 u3 ++ [.copy xB u3])) hb_pro0
    (by simp only [pro0Code, cP0, List.append_assoc]) (by simp [cP0, ldArgX, stScr])
  obtain ⟨hb0_rd, hb0_post⟩ := blockAt_split (o + 28) hb0_mid rfl
  let M0 (c : RAMCfg numRegs) : Prop := ProBase w fp hp0 m0 q0 (rTop m0 fp dst) c ∧ c.data.regs xA = a_g ∧ c.data.regs xS = 0 ∧ c.data.mem (hp0 + 1) = a_g
  let M1 (c : RAMCfg numRegs) : Prop := ProBase w fp hp0 m0 q0 (rTop m0 fp dst) c ∧ c.data.regs xA = a_g ∧ c.data.regs u3 = isB.toNat ∧ c.data.mem (hp0 + 1) = a_g
  let M2 (c : RAMCfg numRegs) : Prop := ProBase w fp hp0 m0 q0 (rTop m0 fp dst) c ∧ c.data.regs xB = isB.toNat ∧ c.data.mem (hp0 + 1) = a_g ∧ c.data.mem (hp0 + 2) = isB.toNat
  let M2a (c : RAMCfg numRegs) : Prop := ProBase w fp hp0 m0 q0 (rLeft m0 fp dst) c ∧ c.data.regs xB = isB.toNat ∧ c.data.regs xE = regA ∧ c.data.mem (hp0 + 1) = a_g ∧ c.data.mem (hp0 + 2) = isB.toNat
  let M3 (c : RAMCfg numRegs) : Prop := ProBase w fp hp0 m0 q0 (rL1 m0 fp dst) c ∧ c.data.regs xB = isB.toNat ∧ c.data.regs xE = regA ∧ c.data.regs xD = regB ∧ c.data.mem (hp0 + 1) = a_g ∧ c.data.mem (hp0 + 2) = isB.toNat
  let M3a (c : RAMCfg numRegs) : Prop := ProBase w fp hp0 m0 q0 (rL2 m0 fp dst) c ∧ c.data.regs xB = isB.toNat ∧ c.data.regs xE = regA ∧ c.data.regs xD = regB ∧ c.data.regs xA = bobR ∧ c.data.mem (hp0 + 1) = a_g ∧ c.data.mem (hp0 + 2) = isB.toNat
  have hP0_pre : ∃ g, DetB (spec := spec) w M p o 19 (ProPre fp hp0 m0 q0 f0) g (fun _ c1 => M0 c1) 19 := by
    have htop_def : m0 (fp + (dst + 1)) = rTop m0 fp dst := rfl
    have hgh_def : m0 (rTop m0 fp dst + 1) = rGhost m0 fp dst := rfl
    exact aStr hb0_pre (fun _ ⟨_, hFp, hHp, hm, _⟩ => by
        have hwfit : Fits w w := Nat.lt_two_pow_self
        have hhd := hL.hdst; have hhb := hL.hhb; have htop := hL.htop
        det_simp [cP0, ldArgX, stScr, hFp, hHp, hm, htop_def, hgh_def]
        exact ⟨fits_64 hw (by decide), hwfit, fits_mono hwfit (Nat.sub_le _ _), shift_one_lt (by omega),
          fits_mono (shift_one_lt (by omega)) (Nat.sub_le _ _), shift_mask_full_lt hw1, hdst_fit,
          fits_64 hw (by decide), fits_mono hfh (by omega), fits_mono hfh (by omega), fits_64 hw (by decide),
          fits_mono hfh (by omega), fits_mono hfh (by omega), fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide)⟩)
      (fun c ⟨hq, hFp, hHp, hm, _⟩ => by
        have hav := execs_avoidRegs [regFp, regHp] cP0 c (by rfl)
        have hmem : (execs cP0 c).data.mem = Function.update m0 (hp0 + 1) a_g := by
          det_simp [cP0, ldArgX, stScr, hFp, hHp, hm, htop_def, hgh_def, a_g]
        exact ⟨⟨(execs_queries cP0 c).trans hq, (hav regFp (by decide)).trans hFp, (hav regHp (by decide)).trans hHp,
          by det_simp [cP0, ldArgX, stScr], by det_simp [cP0, ldArgX, stScr]; exact shift_mask_full hw1,
          by det_simp [cP0, ldArgX, stScr, hFp, hm, htop_def], fun x hx => by rw [hmem, Function.update_of_ne (by omega)]⟩,
          by det_simp [cP0, ldArgX, stScr, hFp, hm, htop_def, hgh_def, a_g], by det_simp [cP0, ldArgX, stScr], by rw [hmem, Function.update_self]⟩) (by simp [cP0, ldArgX, stScr])
  have hP0_rd := detLiftEx (Pre' := M0) (Post := M1)
    (rdBit_det (spec := spec) (M := M) (o + 19) hb0_rd a_g 0 hw (hsl_party.fits_addr0 (by simp) hfp_fit) (fits_64 hw (by decide)))
    (fun _ ⟨⟨_, _, _, hW, hM, _, _⟩, hxA, hxS, _⟩ => ⟨hW, hM, hxA, hxS⟩)
    (fun _ _ ⟨⟨hq, hFp, hHp, hW, hM, hxF, hlow⟩, hxA, _, hm1⟩ ⟨hq1, hm_eq, hK, hu3, _⟩ =>
      ⟨⟨hq1.trans hq, (hK regFp (by decide)).trans hFp, (hK regHp (by decide)).trans hHp,
        (hK xW (by decide)).trans hW, (hK xMask (by decide)).trans hM, (hK xF (by decide)).trans hxF,
        fun x hx => (congrFun hm_eq x).trans (hlow x hx)⟩, (hK xA (by decide)).trans hxA,
       hu3.trans (rdBit_of_slice (hsl_party.ext_mem hlow)), (congrFun hm_eq (hp0 + 1)).trans hm1⟩)
  have hP0_post : ∃ g, DetB (spec := spec) w M p (o + 28) 4 M1 g (fun _ c3 => M2 c3) 4 :=
    aStr hb0_post (fun _ ⟨⟨_, _, hHp, _⟩, _⟩ => by det_simp [stScr, hHp]; exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega)⟩)
      (fun c ⟨hP, _, hu3, hm1⟩ => by
        have hmem : (execs (stScr 2 u3 ++ [.copy xB u3]) c).data.mem = Function.update c.data.mem (hp0 + 2) isB.toNat := by
          det_simp [stScr, hP.2.2.1, hu3]
        exact ⟨proBase_avoid hP (by rfl) ((execs_avoidReg xF (stScr 2 u3 ++ [.copy xB u3]) c (by rfl)).trans hP.2.2.2.2.2.1)
          (fun x hx => by rw [hmem, Function.update_of_ne (by omega)]; exact hP.2.2.2.2.2.2 x hx),
          by det_simp [stScr, hu3], by rw [hmem, Function.update_of_ne (by omega)]; exact hm1, by rw [hmem, Function.update_self]⟩)
  have hmA : m0 (rRegA m0 fp dst + 1) &&& (2 ^ 32 - 1) = regA := by rw [and_two_pow_sub_one, hL.vRegA]
  have hmB : m0 (rRegB m0 fp dst + 1) &&& (2 ^ 32 - 1) = regB := by rw [and_two_pow_sub_one, hL.vRegB]
  have hmBob : m0 (rBobR m0 fp dst + 1) &&& (2 ^ 32 - 1) = bobR := by rw [and_two_pow_sub_one, hL.vBobR]
  have hregA_lt : regA < 2 ^ 32 := by rw [hL.vRegA]; exact Nat.mod_lt _ (by norm_num)
  have hregB_lt : regB < 2 ^ 32 := by rw [hL.vRegB]; exact Nat.mod_lt _ (by norm_num)
  have hbob_lt : bobR < 2 ^ 32 := by rw [hL.vBobR]; exact Nat.mod_lt _ (by norm_num)
  let c1a1 : List (RAMInstr numRegs) := [.load xF xF, .load u1 xF] ++ maskLoad32E ++ [.copy xE xA]
  let c1a2 : List (RAMInstr numRegs) := [.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++ maskLoad32E ++ [.copy xD xA]
  obtain ⟨hb1a1, hb1a2⟩ := blockAt_split (o + 45) (a := c1a1) (b := c1a2) hb1a
    (by simp only [pro1aCode, c1a1, c1a2, List.append_assoc]) (by simp [c1a1, maskLoad32E, const32])
  have hP1a1 : ∃ g, DetB (spec := spec) w M p (o + 32) 13 M2 g (fun _ c' => M2a c') 13 :=
    aStr hb1a1 (fun c ⟨⟨_, _, _, _, _, hxF, hlow⟩, _⟩ => by
        have ht0 : c.data.mem (rTop m0 fp dst) = rLeft m0 fp dst := hlow _ (by have := hL.htop; omega)
        have hl0 : c.data.mem (rLeft m0 fp dst) = rRegA m0 fp dst := hlow _ (by have := hL.hleft; omega)
        have hrA : c.data.mem (rRegA m0 fp dst + 1) = m0 (rRegA m0 fp dst + 1) := hlow _ (by have := hL.pRegA; omega)
        det_simp [c1a1, maskLoad32E, const32, hxF, ht0, hl0, hrA, mask32_const_eq, shl_32_sub_1, and_4294967295, hmA, hL.vRegA.symm]
        have := hL.pRegA; and_intros <;> (first | exact fits_64 hw (by decide) | exact fits_64 hw (by omega) | exact fits_mono hfp_fit (by omega)))
      (fun c ⟨hP, hxB, hm1, hm2⟩ => by
        have ht0 : c.data.mem (rTop m0 fp dst) = rLeft m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.htop; omega)
        have hl0 : c.data.mem (rLeft m0 fp dst) = rRegA m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hleft; omega)
        have hrA : c.data.mem (rRegA m0 fp dst + 1) = m0 (rRegA m0 fp dst + 1) := hP.2.2.2.2.2.2 _ (by have := hL.pRegA; omega)
        have hns := execs_noStore c1a1 c (by rfl)
        exact ⟨proBase_avoid hP (by rfl) (by det_simp [c1a1, maskLoad32E, const32, hP.2.2.2.2.2.1, ht0]) (fun x hx => (congrFun hns x).trans (hP.2.2.2.2.2.2 x hx)),
          (execs_avoidReg xB c1a1 c (by rfl)).trans hxB,
          by det_simp [c1a1, maskLoad32E, const32, hP.2.2.2.2.2.1, ht0, hl0, hrA, mask32_const_eq, shl_32_sub_1, and_4294967295, hmA],
          (congrFun hns _).trans hm1, (congrFun hns _).trans hm2⟩) (by simp [c1a1, maskLoad32E, const32])
  have hP1a2 : ∃ g, DetB (spec := spec) w M p (o + 45) 15 M2a g (fun _ c' => M3 c') 15 :=
    aStr hb1a2 (fun c ⟨⟨_, _, _, _, _, hxF, hlow⟩, _⟩ => by
        have hl1 : c.data.mem (rLeft m0 fp dst + 1) = rL1 m0 fp dst := hlow _ (by have := hL.hleft; omega)
        have hp1_0 : c.data.mem (rL1 m0 fp dst) = rRegB m0 fp dst := hlow _ (by have := hL.hl1; omega)
        have hrB : c.data.mem (rRegB m0 fp dst + 1) = m0 (rRegB m0 fp dst + 1) := hlow _ (by have := hL.pRegB; omega)
        det_simp [c1a2, maskLoad32E, const32, hxF, hl1, hp1_0, hrB, mask32_const_eq, shl_32_sub_1, and_4294967295, hmB, hL.vRegB.symm]
        have := hL.hleft; have := hL.pRegB; and_intros <;> (first | exact fits_64 hw (by decide) | exact fits_64 hw (by omega) | exact fits_mono hfp_fit (by omega)))
      (fun c ⟨hP, hxB, hxE, hm1, hm2⟩ => by
        have hl1 : c.data.mem (rLeft m0 fp dst + 1) = rL1 m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hleft; omega)
        have hp1_0 : c.data.mem (rL1 m0 fp dst) = rRegB m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hl1; omega)
        have hrB : c.data.mem (rRegB m0 fp dst + 1) = m0 (rRegB m0 fp dst + 1) := hP.2.2.2.2.2.2 _ (by have := hL.pRegB; omega)
        have hns := execs_noStore c1a2 c (by rfl)
        exact ⟨proBase_avoid hP (by rfl) (by det_simp [c1a2, maskLoad32E, const32, hP.2.2.2.2.2.1, hl1]) (fun x hx => (congrFun hns x).trans (hP.2.2.2.2.2.2 x hx)),
          (execs_avoidReg xB c1a2 c (by rfl)).trans hxB, (execs_avoidReg xE c1a2 c (by rfl)).trans hxE,
          by det_simp [c1a2, maskLoad32E, const32, hP.2.2.2.2.2.1, hl1, hp1_0, hrB, mask32_const_eq, shl_32_sub_1, and_4294967295, hmB],
          (congrFun hns _).trans hm1, (congrFun hns _).trans hm2⟩) (by simp [c1a2, maskLoad32E, const32])
  let c1b1 : List (RAMInstr numRegs) := [.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++ maskLoad32E
  let c1b2 : List (RAMInstr numRegs) := [.const u2 1, .bin .sub u2 u2 xB, .bin .mul u3 xB xA, .bin .mul u4 u2 xD, .bin .add u3 u3 u4] ++ stScr 9 u3 ++
    [.bin .mul u3 xB xD, .bin .mul u4 u2 xE, .bin .add u3 u3 u4] ++ stScr 10 u3
  obtain ⟨hb1b1, hb1b2⟩ := blockAt_split (o + 74) (a := c1b1) (b := c1b2) hb1b
    (by simp only [pro1bCode, c1b1, c1b2, List.append_assoc]) (by simp [c1b1, maskLoad32E, const32])
  have hP1b1 : ∃ g, DetB (spec := spec) w M p (o + 60) 14 M3 g (fun _ c' => M3a c') 14 :=
    aStr hb1b1 (fun c ⟨⟨_, _, _, _, _, hxF, hlow⟩, _⟩ => by
        have hp1_1 : c.data.mem (rL1 m0 fp dst + 1) = rL2 m0 fp dst := hlow _ (by have := hL.hl1; omega)
        have hp2_0 : c.data.mem (rL2 m0 fp dst) = rBobR m0 fp dst := hlow _ (by have := hL.hl2; omega)
        have hrBob : c.data.mem (rBobR m0 fp dst + 1) = m0 (rBobR m0 fp dst + 1) := hlow _ (by have := hL.pBobR; omega)
        det_simp [c1b1, maskLoad32E, const32, hxF, hp1_1, hp2_0, hrBob, mask32_const_eq, shl_32_sub_1, and_4294967295, hmBob, hL.vBobR.symm]
        have := hL.hl1; have := hL.pBobR; and_intros <;> (first | exact fits_64 hw (by decide) | exact fits_64 hw (by omega) | exact fits_mono hfp_fit (by omega)))
      (fun c ⟨hP, hxB, hxE, hxD, hm1, hm2⟩ => by
        have hp1_1 : c.data.mem (rL1 m0 fp dst + 1) = rL2 m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hl1; omega)
        have hp2_0 : c.data.mem (rL2 m0 fp dst) = rBobR m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hl2; omega)
        have hrBob : c.data.mem (rBobR m0 fp dst + 1) = m0 (rBobR m0 fp dst + 1) := hP.2.2.2.2.2.2 _ (by have := hL.pBobR; omega)
        have hns := execs_noStore c1b1 c (by rfl)
        have hav := execs_avoidRegs [xB, xE, xD] c1b1 c (by rfl)
        exact ⟨proBase_avoid hP (by rfl) (by det_simp [c1b1, maskLoad32E, const32, hP.2.2.2.2.2.1, hp1_1]) (fun x hx => (congrFun hns x).trans (hP.2.2.2.2.2.2 x hx)),
          (hav xB (by decide)).trans hxB, (hav xE (by decide)).trans hxE, (hav xD (by decide)).trans hxD,
          by det_simp [c1b1, maskLoad32E, const32, hP.2.2.2.2.2.1, hp1_1, hp2_0, hrBob, mask32_const_eq, shl_32_sub_1, and_4294967295, hmBob],
          (congrFun hns _).trans hm1, (congrFun hns _).trans hm2⟩) (by simp [c1b1, maskLoad32E, const32])
  have hP1b2 : ∃ g, DetB (spec := spec) w M p (o + 74) 14 M3a g
      (fun _ c' => ProS1 w fp hp0 m0 q0 (rL2 m0 fp dst) a_g isB regA regB bobR c') 14 :=
    aStr hb1b2 (fun _ ⟨hP, hxB, hxE, hxD, hxA, _, _⟩ => by
        det_simp [c1b2, stScr, hP.2.2.1, hxB, hxE, hxD, hxA]
        and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hfh (by omega) | exact fits_64 hw (by cases isB <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega))
      (fun c ⟨hP, hxB, hxE, hxD, hxA, hm1, hm2⟩ => by
        have hmem : (execs c1b2 c).data.mem =
            Function.update (Function.update c.data.mem (hp0 + 9) (if isB then bobR else regB)) (hp0 + 10) (if isB then regB else regA) := by
          det_simp [c1b2, stScr, hP.2.2.1, hxB, hxE, hxD, hxA]; cases isB <;> simp
        refine ⟨proBase_avoid hP (by rfl) ((execs_avoidReg xF c1b2 c (by rfl)).trans hP.2.2.2.2.2.1)
          (fun x hx => by rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hP.2.2.2.2.2.2 x hx), ?_, ?_, ?_, ?_⟩
        all_goals rw [hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]; try assumption) (by simp [c1b2, stScr])
  exact detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx hP0_pre hP0_rd rfl rfl le_rfl) hP0_post rfl rfl le_rfl) hP1a1 rfl rfl le_rfl) hP1a2 rfl rfl le_rfl) hP1b1 rfl rfl le_rfl) hP1b2 rfl rfl le_rfl

set_option linter.unusedSimpArgs false in
private theorem pro2_3_det (dst o : Nat)
    (hb2 : BlockAt p (o + 88) pro2Code) (hb3 : BlockAt p (o + 119) (pro3Code (o + 119)))
    (fp hp0 hb0 q0 : Nat) (m0 : Nat → Nat) (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek kem : List (BitVec 8)) (g : GhostState Bytes) (hw : 64 ≤ w)
    (hL : RecordLayout w fp hp0 hb0 dst m0 regA regB bobR spkU pqspkU opkOpt ek kem g) (hfh : Fits w (hp0 + 20)) :
    ∃ g23, DetB (spec := spec) w M p (o + 88) 58
      (ProS1 w fp hp0 m0 q0 (rL2 m0 fp dst) (rGhost m0 fp dst + 1) (partyToBool g.party) regA regB bobR) g23
      (fun _ c' => ProS3 w fp hp0 m0 q0 (rH3 m0 fp dst) (rGhost m0 fp dst + 1) (partyToBool g.party)
        regA regB bobR (rEk m0 fp dst) spkU opkOpt c') 56 := by
  have hfp_fit : Fits w hp0 := fits_mono hfh (by omega)
  set a_g := rGhost m0 fp dst + 1; set isB := partyToBool g.party
  let M2a (c : RAMCfg numRegs) : Prop := ProS1 w fp hp0 m0 q0 (rH1 m0 fp dst) a_g isB regA regB bobR c ∧ c.data.mem (hp0 + 4) = rEk m0 fp dst
  let MidP2 (c : RAMCfg numRegs) : Prop := ProS1 w fp hp0 m0 q0 (rH3 m0 fp dst) a_g isB regA regB bobR c ∧
    c.data.mem (hp0 + 4) = rEk m0 fp dst ∧ c.data.mem (hp0 + 11) = spkU ∧
    c.data.regs u1 = rOpkOpt m0 fp dst ∧ c.data.regs u4 = 0
  let PostP3 := ProS3 w fp hp0 m0 q0 (rH3 m0 fp dst) a_g isB regA regB bobR (rEk m0 fp dst) spkU opkOpt
  let c2a : List (RAMInstr numRegs) := [.const u5 1, .bin .add xF xF u5, .load xF xF, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++ stScr 4 u1
  let c2b : List (RAMInstr numRegs) := [.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++ maskLoad32E ++
    stScr 11 xA ++ [.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF, .const u4 0]
  obtain ⟨hb2a, hb2b⟩ := blockAt_split (o + 97) (a := c2a) (b := c2b) hb2
    (by simp only [pro2Code, c2a, c2b, List.append_assoc]) (by simp [c2a, stScr])
  have hP2a : ∃ g, DetB (spec := spec) w M p (o + 88) 9
      (ProS1 w fp hp0 m0 q0 (rL2 m0 fp dst) a_g isB regA regB bobR) g (fun _ c1 => M2a c1) 9 :=
    aStr hb2a (fun c ⟨⟨_, _, hHp, _, _, hxF, hlow⟩, _⟩ => by
        have hl2_1 : c.data.mem (rL2 m0 fp dst + 1) = rH0 m0 fp dst := hlow _ (by have := hL.hl2; omega)
        have hh0_1 : c.data.mem (rH0 m0 fp dst + 1) = rH1 m0 fp dst := hlow _ (by have := hL.hh0; omega)
        have hh1_0 : c.data.mem (rH1 m0 fp dst) = rEk m0 fp dst := hlow _ (by have := hL.hh1; omega)
        det_simp [c2a, stScr, hHp, hxF, hl2_1, hh0_1, hh1_0]
        have := hL.hl2; have := hL.hh0; and_intros <;> (first | exact fits_64 hw (by decide) | exact fits_mono hfp_fit (by omega) | exact fits_mono hfh (by omega)))
      (fun c ⟨hP, hm1, hm2, hm9, hm10⟩ => by
        have hl2_1 : c.data.mem (rL2 m0 fp dst + 1) = rH0 m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hl2; omega)
        have hh0_1 : c.data.mem (rH0 m0 fp dst + 1) = rH1 m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hh0; omega)
        have hh1_0 : c.data.mem (rH1 m0 fp dst) = rEk m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hh1; omega)
        have hmem : (execs c2a c).data.mem = Function.update c.data.mem (hp0 + 4) (rEk m0 fp dst) := by
          det_simp [c2a, stScr, hP.2.2.1, hP.2.2.2.2.2.1, hl2_1, hh0_1, hh1_0]
        refine ⟨⟨proBase_avoid hP (by rfl) (by det_simp [c2a, stScr, hP.2.2.2.2.2.1, hl2_1, hh0_1])
          (fun x hx => by rw [hmem, Function.update_of_ne (by omega)]; exact hP.2.2.2.2.2.2 x hx), ?_, ?_, ?_, ?_⟩, ?_⟩
        all_goals rw [hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]; try assumption) (by simp [c2a, stScr])
  have hmSpk : m0 (rSpk m0 fp dst + 1) &&& (2 ^ 32 - 1) = spkU := by rw [and_two_pow_sub_one, hL.vSpk]
  have hspk_lt : spkU < 2 ^ 32 := by rw [hL.vSpk]; exact Nat.mod_lt _ (by norm_num)
  have hP2b : ∃ g, DetB (spec := spec) w M p (o + 97) 22 M2a g (fun _ c' => MidP2 c') 22 :=
    aStr hb2b (fun c ⟨⟨⟨_, _, hHp, _, _, hxF, hlow⟩, _⟩, _⟩ => by
        have hh1_1 : c.data.mem (rH1 m0 fp dst + 1) = rH2 m0 fp dst := hlow _ (by have := hL.hh1; omega)
        have hh2_0 : c.data.mem (rH2 m0 fp dst) = rSpk m0 fp dst := hlow _ (by have := hL.hh2; omega)
        have hrSpk : c.data.mem (rSpk m0 fp dst + 1) = m0 (rSpk m0 fp dst + 1) := hlow _ (by have := hL.pSpk; omega)
        have hh2_1 : c.data.mem (rH2 m0 fp dst + 1) = rH3 m0 fp dst := hlow _ (by have := hL.hh2; omega)
        have hh3_0 : c.data.mem (rH3 m0 fp dst) = rOpkOpt m0 fp dst := hlow _ (by have := hL.hh3; omega)
        det_simp [c2b, maskLoad32E, const32, stScr, hHp, hxF, hh1_1, hh2_0, hrSpk, hh2_1, hh3_0,
          mask32_const_eq, shl_32_sub_1, and_4294967295, hmSpk, hL.vSpk.symm,
          show rH2 m0 fp dst + 1 ≠ hp0 + 11 by have := hL.hh2; omega, show rH3 m0 fp dst ≠ hp0 + 11 by have := hL.hh3; omega]
        have := hL.hh1; have := hL.pSpk; have := hL.hh2
        and_intros <;> (first | exact fits_64 hw (by decide) | exact fits_64 hw (by omega) | exact fits_mono hfp_fit (by omega) | exact fits_mono hfh (by omega)))
      (fun c ⟨⟨hP, hm1, hm2, hm9, hm10⟩, hm4⟩ => by
        have hh1_1 : c.data.mem (rH1 m0 fp dst + 1) = rH2 m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hh1; omega)
        have hh2_0 : c.data.mem (rH2 m0 fp dst) = rSpk m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hh2; omega)
        have hrSpk : c.data.mem (rSpk m0 fp dst + 1) = m0 (rSpk m0 fp dst + 1) := hP.2.2.2.2.2.2 _ (by have := hL.pSpk; omega)
        have hh2_1 : c.data.mem (rH2 m0 fp dst + 1) = rH3 m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hh2; omega)
        have hh3_0 : c.data.mem (rH3 m0 fp dst) = rOpkOpt m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hh3; omega)
        have hmem : (execs c2b c).data.mem = Function.update c.data.mem (hp0 + 11) spkU := by
          det_simp [c2b, maskLoad32E, const32, stScr, hP.2.2.1, hP.2.2.2.2.2.1, hh1_1, hh2_0, hrSpk, hh2_1, hh3_0,
            mask32_const_eq, shl_32_sub_1, and_4294967295, hmSpk, hL.vSpk.symm]
        refine ⟨⟨proBase_avoid hP (by rfl)
            (by det_simp [c2b, maskLoad32E, const32, stScr, hP.2.2.1, hP.2.2.2.2.2.1, hh1_1, hh2_1, show rH2 m0 fp dst + 1 ≠ hp0 + 11 by have := hL.hh2; omega])
            (fun x hx => by rw [hmem, Function.update_of_ne (by omega)]; exact hP.2.2.2.2.2.2 x hx), ?_, ?_, ?_, ?_⟩, ?_, ?_,
          by det_simp [c2b, maskLoad32E, const32, stScr, hP.2.2.1, hP.2.2.2.2.2.1, hh1_1, hh2_1, hh3_0,
            show rH2 m0 fp dst + 1 ≠ hp0 + 11 by have := hL.hh2; omega, show rH3 m0 fp dst ≠ hp0 + 11 by have := hL.hh3; omega],
          by det_simp [c2b, maskLoad32E, const32, stScr]⟩
        all_goals rw [hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]; try assumption) (by simp [c2b, maskLoad32E, const32, stScr])
  let armE : List (RAMInstr numRegs) := [.load u1 u1] ++ maskLoad32E ++ [.const u2 1] ++ stScr 12 u2 ++ stScr 13 xA
  let armT : List (RAMInstr numRegs) := [.const u2 0] ++ stScr 12 u2 ++ stScr 13 u2
  have hb3_ite : BlockAt p (o + 119) (iteCode (.eq u1 u4) armE armT (o + 119)) := hb3
  obtain ⟨hbE, hbT⟩ := ite_arms ((o + 119) + 1) ((o + 119) + 18 + 2) hb3_ite rfl (by simp [armE])
  have hP3 : ∃ g3, DetB (spec := spec) w M p (o + 119) 27 MidP2 g3 (fun _ c' => PostP3 c') 25 := by
    cases hOpt : opkOpt with
    | none =>
      have hc0 := hL.opkNone hOpt
      have hT : ∃ g, DetB (spec := spec) w M p ((o + 119) + 18 + 2) 7 MidP2 g (fun _ c' => PostP3 c') 7 :=
        aStr hbT (fun _ ⟨⟨⟨_, _, hHp, _⟩, _⟩, _⟩ => by det_simp [armT, stScr, hHp]; and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hfh (by omega))
          (fun c ⟨⟨hP, hm1, hm2, hm9, hm10⟩, hm4, hm11, _, _⟩ => by
            have hmem : (execs armT c).data.mem = Function.update (Function.update c.data.mem (hp0 + 12) 0) (hp0 + 13) 0 := by det_simp [armT, stScr, hP.2.2.1]
            dsimp only [PostP3]; rw [hOpt]
            refine ⟨⟨proBase_avoid hP (by rfl) ((execs_avoidReg xF armT c (by rfl)).trans hP.2.2.2.2.2.1)
              (fun x hx => by rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hP.2.2.2.2.2.2 x hx), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
            all_goals rw [hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self,
              Option.isSome_none, Option.getD_none, Bool.false_eq_true, Bool.toNat_false, ↓reduceIte]; try assumption) (by simp [armT, stScr])
      exact detMonoEx (iteTrue (Pre := MidP2) hb3_ite hT (fun _ _ hc => by simp [condHolds, hc.2.2.2.1, hc.2.2.2.2, hc0])
        (fun _ _ h => h) (by simp [armE]) (by simp [armT]) (by simp [armE, armT])) (fun _ h => h) (fun _ _ _ h => h) (by omega)
    | some u =>
      obtain ⟨hc_pos, hc_hp, hp_hp, hu_eq⟩ := hL.opkSome u hOpt
      have hmU : m0 (m0 (rOpkOpt m0 fp dst) + 1) &&& (2 ^ 32 - 1) = u := by rw [and_two_pow_sub_one, hu_eq]
      have hu_lt : u < 2 ^ 32 := by rw [hu_eq]; exact Nat.mod_lt _ (by norm_num)
      have hE : ∃ g, DetB (spec := spec) w M p ((o + 119) + 1) 18 MidP2 g (fun _ c' => PostP3 c') 18 :=
        aStr hbE (fun c ⟨⟨⟨_, _, hHp, _, _, _, hlow⟩, _⟩, _, _, hu1, _⟩ => by
            have hc0 : c.data.mem (rOpkOpt m0 fp dst) = m0 (rOpkOpt m0 fp dst) := hlow _ (by omega)
            have hrU : c.data.mem (m0 (rOpkOpt m0 fp dst) + 1) = m0 (m0 (rOpkOpt m0 fp dst) + 1) := hlow _ (by omega)
            det_simp [armE, maskLoad32E, const32, stScr, hHp, hu1, hc0, hrU, mask32_const_eq, shl_32_sub_1, and_4294967295, hmU, hu_eq.symm]
            and_intros <;> first | exact fits_64 hw (by decide) | exact fits_64 hw (by omega) | exact fits_mono hfp_fit (by omega) | exact fits_mono hfh (by omega))
          (fun c ⟨⟨hP, hm1, hm2, hm9, hm10⟩, hm4, hm11, hu1, _⟩ => by
            have hc0 : c.data.mem (rOpkOpt m0 fp dst) = m0 (rOpkOpt m0 fp dst) := hP.2.2.2.2.2.2 _ (by omega)
            have hrU : c.data.mem (m0 (rOpkOpt m0 fp dst) + 1) = m0 (m0 (rOpkOpt m0 fp dst) + 1) := hP.2.2.2.2.2.2 _ (by omega)
            have hmem : (execs armE c).data.mem = Function.update (Function.update c.data.mem (hp0 + 12) 1) (hp0 + 13) u := by
              det_simp [armE, maskLoad32E, const32, stScr, hP.2.2.1, hu1, hc0, hrU, mask32_const_eq, shl_32_sub_1, and_4294967295, hmU, hu_eq.symm]
            dsimp only [PostP3]; rw [hOpt]
            refine ⟨⟨proBase_avoid hP (by rfl) ((execs_avoidReg xF armE c (by rfl)).trans hP.2.2.2.2.2.1)
              (fun x hx => by rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hP.2.2.2.2.2.2 x hx), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
            all_goals rw [hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self,
              Option.isSome_some, Option.getD_some, Bool.toNat_true, ↓reduceIte]; try assumption) (by simp [armE, maskLoad32E, const32, stScr])
      exact detMonoEx (iteFalse (Pre := MidP2) hb3_ite (fun _ _ h => h) hE
        (fun _ _ hc => by simp [condHolds, hc.2.2.2.1, hc.2.2.2.2, show rOpkOpt m0 fp dst ≠ 0 by omega])
        (fun _ _ h => h) rfl (by simp [armE]) (by simp [armE, armT])) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact detSeqEx (detSeqEx hP2a hP2b rfl rfl le_rfl) hP3 rfl rfl le_rfl

set_option linter.unusedSimpArgs false in
theorem prologue_det (dst o : Nat) (hb : BlockAt p o (prologueCode w dst o))
    (fp hp0 hb0 f0 q0 : Nat) (m0 : Nat → Nat)
    (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek kem : List (BitVec 8)) (g : GhostState Bytes)
    (hw : 64 ≤ w) (hdst_fit : Fits w dst)
    (hL : RecordLayout w fp hp0 hb0 dst m0 regA regB bobR spkU pqspkU opkOpt ek kem g)
    (hfh : Fits w (hp0 + 20)) :
    ∃ gP, DetB (spec := spec) w M p o 187
      (ProPre fp hp0 m0 q0 f0)
      gP
      (fun _ c' =>
        ScanSt w fp hp0 m0 q0 (rGhost m0 fp dst + 1) 1 0 (hp0 + 16) 0
          (partyToBool g.party) (rEk m0 fp dst) (rKem m0 fp dst)
          (if partyToBool g.party then bobR else regB)
          (if partyToBool g.party then regB else regA)
          spkU opkOpt pqspkU c')
      220 := by
  have hfp_fit : Fits w hp0 := fits_mono hfh (by omega)
  set a_g := rGhost m0 fp dst + 1; set isB := partyToBool g.party
  obtain ⟨hb_pro0, hbp1⟩ := blockAt_split (o + 32) (a := pro0Code w dst)
    (b := pro1aCode ++ (pro1bCode ++ (pro2Code ++ (pro3Code (o + 119) ++ pro4Code))))
    hb (by simp only [prologueCode, List.append_assoc])
  obtain ⟨hb1a, hbp2⟩ := blockAt_split (o + 60) hbp1 rfl
  obtain ⟨hb1b, hbp3⟩ := blockAt_split (o + 88) hbp2 rfl
  obtain ⟨hb2, hbp4⟩ := blockAt_split (o + 119) hbp3 rfl
  obtain ⟨hb3, hb4⟩ := blockAt_split (o + 146) hbp4 rfl
  have h01 := pro0_1_det (spec := spec) (M := M) dst o hb_pro0 hb1a hb1b fp hp0 hb0 f0 q0 m0 regA regB bobR spkU pqspkU opkOpt ek kem g hw hdst_fit hL hfh
  have h23 := pro2_3_det (spec := spec) (M := M) dst o hb2 hb3 fp hp0 hb0 q0 m0 regA regB bobR spkU pqspkU opkOpt ek kem g hw hL hfh
  have hmPq : m0 (rPqspk m0 fp dst + 1) &&& (2 ^ 32 - 1) = pqspkU := by rw [and_two_pow_sub_one, hL.vPqspk]
  have hpq_lt : pqspkU < 2 ^ 32 := by rw [hL.vPqspk]; exact Nat.mod_lt _ (by norm_num)
  let c4a : List (RAMInstr numRegs) := [.const u5 1, .bin .add xF xF u5, .load xF xF, .load u1 xF] ++ maskLoad32E ++ stScr 14 xA
  let c4b : List (RAMInstr numRegs) := [.const u5 1, .bin .add u1 xF u5, .load u1 u1] ++ stScr 5 u1 ++ [.const u1 0] ++ stScr 3 u1 ++ stScr 15 u1
  let c4c : List (RAMInstr numRegs) := [.const u1 8, .const u5 8, .bin .add u1 u1 u5, .bin .add u1 regHp u1] ++ stScr 6 u1 ++ ldScr 1 xA ++ [.const xS 1]
  obtain ⟨hb4a, hb4bc⟩ := blockAt_split (o + 163) (a := c4a) (b := c4b ++ c4c) hb4
    (by simp only [pro4Code, c4a, c4b, c4c, List.append_assoc]) (by simp [c4a, maskLoad32E, const32, stScr])
  obtain ⟨hb4b, hb4c⟩ := blockAt_split (o + 176) hb4bc rfl (by simp [c4b, stScr])
  let M4a (c : RAMCfg numRegs) : Prop := ProS3 w fp hp0 m0 q0 (rH4 m0 fp dst) a_g isB regA regB bobR (rEk m0 fp dst) spkU opkOpt c ∧ c.data.mem (hp0 + 14) = pqspkU
  let M4b (c : RAMCfg numRegs) : Prop := M4a c ∧ c.data.mem (hp0 + 5) = rKem m0 fp dst ∧ c.data.mem (hp0 + 3) = 0 ∧ c.data.mem (hp0 + 15) = 0
  have hP4a : ∃ g, DetB (spec := spec) w M p (o + 146) 17
      (ProS3 w fp hp0 m0 q0 (rH3 m0 fp dst) a_g isB regA regB bobR (rEk m0 fp dst) spkU opkOpt) g (fun _ c' => M4a c') 17 :=
    aStr hb4a (fun c ⟨⟨⟨_, _, hHp, _, _, hxF, hlow⟩, _⟩, _⟩ => by
        have hh3_1 : c.data.mem (rH3 m0 fp dst + 1) = rH4 m0 fp dst := hlow _ (by have := hL.hh3; omega)
        have hh4_0 : c.data.mem (rH4 m0 fp dst) = rPqspk m0 fp dst := hlow _ (by have := hL.hh4; omega)
        have hrPq : c.data.mem (rPqspk m0 fp dst + 1) = m0 (rPqspk m0 fp dst + 1) := hlow _ (by have := hL.pPqspk; omega)
        det_simp [c4a, maskLoad32E, const32, stScr, hHp, hxF, hh3_1, hh4_0, hrPq, mask32_const_eq, shl_32_sub_1, and_4294967295, hmPq, hL.vPqspk.symm]
        have := hL.hh3; have := hL.pPqspk
        and_intros <;> (first | exact fits_64 hw (by decide) | exact fits_64 hw (by omega) | exact fits_mono hfp_fit (by omega) | exact fits_mono hfh (by omega)))
      (fun c ⟨⟨hP, hm1, hm2, hm9, hm10⟩, hm4, hm11, hm12, hm13⟩ => by
        have hh3_1 : c.data.mem (rH3 m0 fp dst + 1) = rH4 m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hh3; omega)
        have hh4_0 : c.data.mem (rH4 m0 fp dst) = rPqspk m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hh4; omega)
        have hrPq : c.data.mem (rPqspk m0 fp dst + 1) = m0 (rPqspk m0 fp dst + 1) := hP.2.2.2.2.2.2 _ (by have := hL.pPqspk; omega)
        have hmem : (execs c4a c).data.mem = Function.update c.data.mem (hp0 + 14) pqspkU := by
          det_simp [c4a, maskLoad32E, const32, stScr, hP.2.2.1, hP.2.2.2.2.2.1, hh3_1, hh4_0, hrPq, mask32_const_eq, shl_32_sub_1, and_4294967295, hmPq, hL.vPqspk.symm]
        refine ⟨⟨⟨proBase_avoid hP (by rfl) (by det_simp [c4a, maskLoad32E, const32, stScr, hP.2.2.2.2.2.1, hh3_1])
          (fun x hx => by rw [hmem, Function.update_of_ne (by omega)]; exact hP.2.2.2.2.2.2 x hx), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
        all_goals rw [hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]; try assumption) (by simp [c4a, maskLoad32E, const32, stScr])
  have hP4b : ∃ g, DetB (spec := spec) w M p (o + 163) 13 M4a g (fun _ c' => M4b c') 13 :=
    aStr hb4b (fun c ⟨⟨⟨⟨_, _, hHp, _, _, hxF, _⟩, _⟩, _⟩, _⟩ => by
        det_simp [c4b, stScr, hHp, hxF]; have := hL.hh4
        and_intros <;> (first | exact fits_64 hw (by decide) | exact fits_mono hfp_fit (by omega) | exact fits_mono hfh (by omega)))
      (fun c ⟨⟨⟨hP, hm1, hm2, hm9, hm10⟩, hm4, hm11, hm12, hm13⟩, hm14⟩ => by
        have hh4_1 : c.data.mem (rH4 m0 fp dst + 1) = rKem m0 fp dst := hP.2.2.2.2.2.2 _ (by have := hL.hh4; omega)
        have hmem : (execs c4b c).data.mem = Function.update (Function.update (Function.update c.data.mem (hp0 + 5) (rKem m0 fp dst)) (hp0 + 3) 0) (hp0 + 15) 0 := by
          det_simp [c4b, stScr, hP.2.2.1, hP.2.2.2.2.2.1, hh4_1]
        refine ⟨⟨⟨⟨proBase_avoid hP (by rfl) ((execs_avoidReg xF c4b c (by rfl)).trans hP.2.2.2.2.2.1)
          (fun x hx => by rw [hmem]; simp (discharger := omega) only [Function.update_of_ne]; exact hP.2.2.2.2.2.2 x hx), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
        all_goals rw [hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]; try assumption) (by simp [c4b, stScr])
  have hP4c : ∃ g, DetB (spec := spec) w M p (o + 176) 11 M4b g
      (fun _ c' => ScanSt w fp hp0 m0 q0 a_g 1 0 (hp0 + 16) 0 isB (rEk m0 fp dst) (rKem m0 fp dst)
        (if isB then bobR else regB) (if isB then regB else regA) spkU opkOpt pqspkU c') 11 :=
    aStr hb4c (fun _ ⟨⟨⟨⟨_, _, hHp, _⟩, _⟩, _⟩, _⟩ => by det_simp [c4c, stScr, ldScr, hHp]; and_intros <;> (first | exact fits_64 hw (by decide) | exact fits_mono hfh (by omega)))
      (fun c ⟨⟨⟨⟨hP, hm1, hm2, hm9, hm10⟩, hm4, hm11, hm12, hm13⟩, hm14⟩, hm5, hm3, hm15⟩ => by
        have hmem : (execs c4c c).data.mem = Function.update c.data.mem (hp0 + 6) (hp0 + 16) := by det_simp [c4c, stScr, ldScr, hP.2.2.1]
        have hav := execs_avoidRegs [regFp, regHp, xW, xMask] c4c c (by rfl)
        refine ⟨(execs_queries c4c c).trans hP.1, (hav regFp (by decide)).trans hP.2.1, (hav regHp (by decide)).trans hP.2.2.1,
          (hav xW (by decide)).trans hP.2.2.2.1, (hav xMask (by decide)).trans hP.2.2.2.2.1,
          by det_simp [c4c, stScr, ldScr, hP.2.2.1, show hp0 + 1 ≠ hp0 + 6 by omega, hm1], by det_simp [c4c, stScr, ldScr],
          fun x hx => by rw [hmem, Function.update_of_ne (by omega)]; exact hP.2.2.2.2.2.2 x hx,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals rw [hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]; try assumption) (by simp [c4c, stScr, ldScr])
  exact detSeqEx (detSeqEx (detSeqEx (detSeqEx h01 h23 rfl rfl le_rfl) hP4a rfl rfl le_rfl) hP4b rfl rfl le_rfl) hP4c rfl rfl (by omega)

/-! ### Stage (a) sub-block proofs -/

private theorem lebLen_1572_add {d : Nat} (hd : d ≤ 6) :
    lebLen ((1572 + d) % 2 ^ 64) = 2 := by
  have hmod : (1572 + d) % 2 ^ 64 = 1572 + d := Nat.mod_eq_of_lt (by omega)
  have hdiv : (1572 + d) / 128 < 128 := by omega
  rw [hmod, lebLen_step (by omega), lebLen, leb_lt128 hdiv]
  rfl

private theorem u32FldLen_le_6 {u : Nat} (hu : u < 2 ^ 32) : u32FldLen u ≤ 6 := by
  unfold u32FldLen; split_ifs
  · omega
  · have := lebLen_u32 hu; omega

private theorem i32FldLen_le_11 {u : Nat} (hu : u < 2 ^ 32) : i32FldLen u ≤ 11 := by
  unfold i32FldLen; split_ifs
  · omega
  · have := lebLen_u64 (sext32_lt hu); omega

private theorem segA1a_det (o : Nat) (hb1a : BlockAt p o (segA1aCode o))
    (K : ScanCtx) (ver : BitVec 32)
    (hw : 64 ≤ w) (hfh : Fits w (K.hp0 + 20))
    (hsl_ver : SliceAt w K.m0 K.a_g K.hp0 1 (BitCodec.encode ver)) :
    ∃ ga, DetB (spec := spec) w M p o 70 (SSt w K 1 0 (K.hp0 + 16) 0) ga
      (fun _ c' => SSt w K 289 (u32FldLen ver.toNat + 35) (K.hp0 + 16) 0 c') 130 := by
  obtain ⟨hb0, hbm⟩ := blockAt_split (o + 28) (a := rdKCode 4 8 ++ [.copy xA u3])
    (b := u32FldLenCode (o + 28) ++ ((constByte u2 35#8 ++ [.bin .add u3 u3 u2] ++ addTot u3 ++ ldScr 1 xA) ++
      (const32 u4 ++ const256 u5 ++ [.bin .add u4 u4 u5, .bin .add xS xS u4])))
    hb1a (by simp only [segA1aCode, List.append_assoc])
  obtain ⟨hbRd, hbCp⟩ := blkSplit (oB := o + 27) hb0 (by simp)
  obtain ⟨hbU, hbm2⟩ := blkSplit (oB := o + 44) hbm (by simp)
  obtain ⟨hbAdd, hbAdv⟩ := blkSplit (oB := o + 60) hbm2 (by simp)
  have hu32_le := u32FldLen_le_6 ver.isLt
  have hR0 := detLiftEx (rdK_det (spec := spec) (M := M) o 4 8 hbRd K.a_g 1 hw (by decide) (by decide) (by decide)
      (hsl_ver.fits_addr1 (by rw [encode_bv_length]; decide) (fits_mono hfh (by omega))) (fits_64 hw (by decide)))
    (Pre' := SSt w K 1 0 (K.hp0 + 16) 0)
    (Post := fun c1 => SSt w K 1 0 (K.hp0 + 16) 0 c1 ∧ c1.data.regs u3 = ver.toNat)
    (fun _ hS => ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1⟩)
    (fun _ _ hS ⟨hq1, hm1, hK1, hu3⟩ =>
      ⟨scanSt_of_mem_eq hS (hq1.trans hS.1) hm1
        ((hK1 regFp (by decide)).trans hS.2.1) ((hK1 regHp (by decide)).trans hS.2.2.1)
        ((hK1 xW (by decide)).trans hS.2.2.2.1) ((hK1 xMask (by decide)).trans hS.2.2.2.2.1)
        ((hK1 xA (by decide)).trans hS.2.2.2.2.2.1) ((hK1 xS (by decide)).trans hS.2.2.2.2.2.2.1),
       hu3.trans (rd32_of_slice hw ver (hsl_ver.ext_mem hS.2.2.2.2.2.2.2.1))⟩)
  have hCp : ∃ g, DetB (spec := spec) w M p (o + 27) 1
      (fun c1 => SSt w K 1 0 (K.hp0 + 16) 0 c1 ∧ c1.data.regs u3 = ver.toNat) g
      (fun _ c2 => SCarry w K 1 0 (K.hp0 + 16) 0 c2 ∧ c2.data.regs xA = ver.toNat) 1 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 27) hbCp).mono'
      (fun _ _ => ⟨trivial, trivial⟩)
      (fun c1 _ ⟨hS, hu3⟩ _ => ⟨⟨c1, hS, hS.1, rfl, fun i _ hne => by det_simp [hne]⟩, by det_simp [hu3]⟩) le_rfl⟩
  have hU := liftQEx (scan_u32_det (spec := spec) (M := M) (o + 28) hbU ver.toNat K.q0 hw ver.isLt)
    (Pre' := fun c2 => SCarry w K 1 0 (K.hp0 + 16) 0 c2 ∧ c2.data.regs xA = ver.toNat)
    (Post := fun c' => SCarry w K 1 0 (K.hp0 + 16) 0 c' ∧ c'.data.regs u3 = u32FldLen ver.toNat)
    (fun _ ⟨⟨_, _, hq, _, _⟩, hxA⟩ => ⟨hq, hxA⟩)
    (fun _ _ ⟨⟨c0, hS0, _, hm0, hK0⟩, _⟩ ⟨hq', hm', hu3', hK'⟩ =>
      ⟨⟨c0, hS0, hq', hm'.trans hm0, fun i hi hA => (hK' i hi hA).trans (hK0 i hi hA)⟩, hu3'⟩)
  have hAdd := detLiftEx (scan_addByteTot_det (spec := spec) (M := M) (o + 44) 35#8 hbAdd K 1 0
      (K.hp0 + 16) 0 (u32FldLen ver.toNat) hw hfh (by omega) (fits_64 hw (by omega)))
    (fun _ h => h) (fun _ _ _ ⟨hS, _⟩ => by simpa using hS)
  have hAdv : ∃ g, DetB (spec := spec) w M p (o + 60) 10
      (SSt w K 1 (u32FldLen ver.toNat + 35) (K.hp0 + 16) 0) g
      (fun _ c' => SSt w K 289 (u32FldLen ver.toNat + 35) (K.hp0 + 16) 0 c') 10 :=
    aStr hbAdv (fun _ hS => by det_simp [const32, const256, hS.2.2.2.2.2.2.1]; and_intros <;> exact fits_64 hw (by decide))
      (fun _ hS => scanSt_avoid_noStore hS (by rfl) (by rfl) (by det_simp [const32, const256, hS.2.2.2.2.2.2.1]))
  exact detSeqEx (detSeqEx (detSeqEx (detSeqEx hR0 hCp) hU) hAdd) hAdv rfl rfl (by omega)

private theorem segA1b_det (o : Nat) (hb1b : BlockAt p o segA1bCode)
    (K : ScanCtx) (tot_in : Nat) (remIsSome : Bool)
    (hw : 64 ≤ w) (hfh : Fits w (K.hp0 + 20)) (htot_le : tot_in ≤ 50)
    (hsl_rem_tag : SliceAt w K.m0 K.a_g K.hp0 289 [remIsSome]) :
    ∃ gb, DetB (spec := spec) w M p o 35 (SSt w K 289 tot_in (K.hp0 + 16) 0) gb
      (fun _ c' => SSt w K (289 + (256 * remIsSome.toNat + 1) + 256) (tot_in + 35 * remIsSome.toNat) (K.hp0 + 16) 0 c') 35 := by
  obtain ⟨hbRd, hb1⟩ := blockAt_split (o + 9) (a := rdBitCode)
    (b := (const256 u5 ++ [.bin .mul u5 u5 u3, .const u4 1, .bin .add u5 u5 u4, .bin .add xS xS u5]) ++
      (constByte u2 35#8 ++ [.bin .mul u2 u2 u3] ++ addTot u2 ++ const256 u5 ++ [.bin .add xS xS u5]))
    hb1b (by simp only [segA1bCode, List.append_assoc])
  obtain ⟨hbS1, hbS2⟩ := blockAt_split (o + 17) hb1 rfl
  have hRb := detLiftEx (scan_rdBit_det (spec := spec) (M := M) o hbRd K 289 tot_in (K.hp0 + 16) 0
      remIsSome hw (fits_mono hfh (by omega)) (fits_64 hw (by decide)) hsl_rem_tag)
    (Post := fun c1 => SSt w K 289 tot_in (K.hp0 + 16) 0 c1 ∧ c1.data.regs u3 = remIsSome.toNat)
    (fun _ h => h) (fun _ _ _ ⟨hS, _, hu3, _⟩ => ⟨hS, hu3⟩)
  have his_le : remIsSome.toNat ≤ 1 := by cases remIsSome <;> simp
  have hS1 : ∃ g, DetB (spec := spec) w M p (o + 9) 8
      (fun c1 => SSt w K 289 tot_in (K.hp0 + 16) 0 c1 ∧ c1.data.regs u3 = remIsSome.toNat) g
      (fun _ c2 => SSt w K (289 + (256 * remIsSome.toNat + 1)) tot_in (K.hp0 + 16) 0 c2 ∧ c2.data.regs u3 = remIsSome.toNat) 8 :=
    aStr hbS1 (fun _ ⟨hS, hu3⟩ => by det_simp [const256, hS.2.2.2.2.2.2.1, hu3]; and_intros <;> first | exact fits_64 hw (by decide) | exact fits_64 hw (by omega))
      (fun c1 ⟨hS, hu3⟩ => ⟨scanSt_avoid_noStore hS (by rfl) (by rfl) (by det_simp [const256, hS.2.2.2.2.2.2.1, hu3]),
        (execs_avoidReg u3 _ c1 (by rfl)).trans hu3⟩)
  have hS2 : ∃ g, DetB (spec := spec) w M p (o + 17) 18
      (fun c2 => SSt w K (289 + (256 * remIsSome.toNat + 1)) tot_in (K.hp0 + 16) 0 c2 ∧ c2.data.regs u3 = remIsSome.toNat) g
      (fun _ c' => SSt w K (289 + (256 * remIsSome.toNat + 1) + 256) (tot_in + 35 * remIsSome.toNat) (K.hp0 + 16) 0 c') 18 :=
    aStr hbS2 (fun _ ⟨hS, hu3⟩ => by
        det_simp [const256, constByte, constByte_val, addTot, ldScr, stScr,
          show (35#8 : BitVec 8).toNat = 35 from rfl, hS.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.1, hu3]
        and_intros <;> first | exact fits_64 hw (by decide) | exact fits_64 hw (by omega) | exact fits_mono hfh (by omega))
      (fun c2 ⟨hS, hu3⟩ => scanSt_avoid_upd3 hS (by rfl)
        (by det_simp [const256, constByte, constByte_val, addTot, ldScr, stScr,
              show (35#8 : BitVec 8).toNat = 35 from rfl, show (35 / 16) <<< 4 + 35 % 16 = 35 from rfl,
              hS.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.1, hu3])
        (by det_simp [const256, constByte, addTot, ldScr, stScr, hS.2.2.2.2.2.2.1]))
  exact detSeqEx (detSeqEx hRb hS1 rfl rfl le_rfl) hS2 rfl rfl le_rfl

private theorem segA1c_det (o : Nat) (hb1c : BlockAt p o (segA1cCode o))
    (K : ScanCtx) (S5 tot_in : Nat) (prev : BitVec 32)
    (hw : 64 ≤ w) (hfh : Fits w (K.hp0 + 20)) (hS5_le : S5 ≤ 900) (htot_le : tot_in ≤ 100)
    (hsl_prev : SliceAt w K.m0 K.a_g K.hp0 S5 (BitCodec.encode prev)) :
    ∃ gc, DetB (spec := spec) w M p o 65 (SSt w K S5 tot_in (K.hp0 + 16) 0) gc
      (fun _ c' => SSt w K (S5 + 32) (tot_in + 34 + u32FldLen prev.toNat) (K.hp0 + 16) 0 c') 130 := by
  have hu32_p := u32FldLen_le_6 prev.isLt
  exact detMonoEx (scan_rd32_addByteTot_det (spec := spec) (M := M) o 34#8 hb1c K S5
    tot_in (K.hp0 + 16) 0 prev hw hfh (fits_64 hw (by omega)) (fits_64 hw (by omega)) hsl_prev)
    (fun _ h => h) (fun _ _ _ h => by simpa [Nat.add_assoc, Nat.add_comm] using h) (by omega)

set_option linter.unusedSimpArgs false in
private theorem segA1_det (o : Nat) (hb : BlockAt p o (segA1Code o))
    (K : ScanCtx) (g : GhostState Bytes) (tail : List Bool)
    (hw : 64 ≤ w) (hfh : Fits w (K.hp0 + 20))
    (hsl : SliceAt w K.m0 K.a_g K.hp0 1
      (BitCodec.encode g.session.sessionVersion ++
        (BitCodec.encode g.session.localIdentity ++
          (BitCodec.encode g.session.remoteIdentity ++
            (BitCodec.encode g.session.rootKey ++
              (BitCodec.encode g.session.previousCounter ++ tail)))))) :
    let st := g.session
    let remBits := match st.remoteIdentity with | none => 1 | some _ => 257
    let remWire := match st.remoteIdentity with | none => 0 | some _ => 35
    let tot1 := u32FldLen st.sessionVersion.toNat + 35 + remWire + 34 + u32FldLen st.previousCounter.toNat
    ∃ g1, DetB (spec := spec) w M p o 170 (SSt w K 1 0 (K.hp0 + 16) 0) g1
      (fun _ c' => SSt w K (1 + 288 + remBits + 288) tot1 (K.hp0 + 16) 0 c') 300 := by
  set st := g.session
  have hsl2 : SliceAt w K.m0 K.a_g K.hp0 33
      (BitCodec.encode st.localIdentity ++ (BitCodec.encode st.remoteIdentity ++
        (BitCodec.encode st.rootKey ++ (BitCodec.encode st.previousCounter ++ tail)))) := by
    simpa [encode_bv_length] using hsl.right
  have hsl3 : SliceAt w K.m0 K.a_g K.hp0 289
      (BitCodec.encode st.remoteIdentity ++ (BitCodec.encode st.rootKey ++ (BitCodec.encode st.previousCounter ++ tail))) := by
    simpa [encode_idKey_len] using hsl2.right
  set remBits := match st.remoteIdentity with | none => 1 | some _ => 257
  set remWire := match st.remoteIdentity with | none => 0 | some _ => 35
  have hrem_enc_len : (BitCodec.encode st.remoteIdentity).length = remBits := by
    dsimp only [remBits, st]; cases g.session.remoteIdentity <;> simp [encode_opt_none, encode_opt_some, encode_idKey_len]
  have hsl_rem_tag : SliceAt w K.m0 K.a_g K.hp0 289 [st.remoteIdentity.isSome] := by
    cases hrem : st.remoteIdentity with
    | none => rw [hrem, encode_opt_none] at hsl3; simpa using hsl3.left
    | some _ => rw [hrem, encode_opt_some] at hsl3; simpa using hsl3.left.left
  have hsl4 : SliceAt w K.m0 K.a_g K.hp0 (289 + remBits)
      (BitCodec.encode st.rootKey ++ (BitCodec.encode st.previousCounter ++ tail)) := by
    simpa [hrem_enc_len] using hsl3.right
  have hsl_prev : SliceAt w K.m0 K.a_g K.hp0 (289 + remBits + 256) (BitCodec.encode st.previousCounter) :=
    (by simpa [encode_bv_length, Nat.add_assoc] using hsl4.right : SliceAt w K.m0 K.a_g K.hp0 (289 + remBits + 256) _).left
  obtain ⟨hb1a, hb1bc⟩ := blockAt_split (o + 70) (a := segA1aCode o) (b := segA1bCode ++ segA1cCode (o + 105))
    hb (by simp only [segA1Code, List.append_assoc])
  obtain ⟨hb1b, hb1c⟩ := blockAt_split (o + 105) hb1bc rfl
  have hu32_v := u32FldLen_le_6 st.sessionVersion.isLt
  have hrb_eq : 256 * st.remoteIdentity.isSome.toNat + 1 = remBits := by dsimp only [remBits, st]; cases g.session.remoteIdentity <;> rfl
  have hrw_eq : 35 * st.remoteIdentity.isSome.toNat = remWire := by dsimp only [remWire, st]; cases g.session.remoteIdentity <;> rfl
  have hrb_le : remBits ≤ 257 := by dsimp only [remBits, st]; cases g.session.remoteIdentity <;> simp
  have hrw_le : remWire ≤ 35 := by dsimp only [remWire, st]; cases g.session.remoteIdentity <;> simp
  have hga := segA1a_det (spec := spec) (M := M) o hb1a K st.sessionVersion hw hfh hsl.left
  have hgb := segA1b_det (spec := spec) (M := M) (o + 70) hb1b K (u32FldLen st.sessionVersion.toNat + 35)
    st.remoteIdentity.isSome hw hfh (by omega) hsl_rem_tag
  rw [hrb_eq, hrw_eq] at hgb
  have hgc := segA1c_det (spec := spec) (M := M) (o + 105) hb1c K (289 + remBits + 256)
    (u32FldLen st.sessionVersion.toNat + 35 + remWire) st.previousCounter hw hfh (by omega) (by omega) hsl_prev
  exact detMonoEx (detSeqEx (detSeqEx hga hgb) hgc rfl rfl (by omega))
    (fun _ h => h) (fun _ _ _ h => by rwa [show 289 + remBits + 256 + 32 = 1 + 288 + remBits + 288 by omega] at h) le_rfl

private def scWireLen : Option SenderChain → Nat
  | none => 0
  | some sc => 107 + u32FldLen sc.chainKey.index.toNat

set_option linter.unusedSimpArgs false in
private theorem segA2_det (o : Nat) (hb : BlockAt p o (segA2Code o))
    (K : ScanCtx) (S tot : Nat) (sc? : Option SenderChain) (tail : List Bool)
    (hw : 64 ≤ w) (hfh : Fits w (K.hp0 + 20))
    (hsl : SliceAt w K.m0 K.a_g K.hp0 S (BitCodec.encode sc? ++ tail))
    (htot_fit : Fits w (tot + 120)) :
    ∃ g2, DetB (spec := spec) w M p o 85 (SSt w K S tot (K.hp0 + 16) 0) g2
      (fun _ c' => SSt w K (S + (BitCodec.encode sc?).length) (tot + scWireLen sc?) (K.hp0 + 16) 0 c') 160 := by
  have hsl_tag : SliceAt w K.m0 K.a_g K.hp0 S [sc?.isSome] := by
    cases hsc : sc? with
    | none => rw [hsc, encode_opt_none] at hsl; simpa using hsl.left
    | some sc => rw [hsc, encode_opt_some] at hsl; simpa using hsl.left.left
  have hfS1 : Fits w (S + 1) := fits_mono hsl.1 (by cases sc? <;> simp [encode_opt_none, encode_opt_some])
  obtain ⟨hbPre, hbI⟩ := blockAt_split (o + 11) (a := rdBitCode ++ [.const u5 1, .bin .add xS xS u5])
    (b := iteCode (.eq u3 u4) (scSomeArm (o + 12)) [] (o + 11)) hb (by simp only [segA2Code, List.append_assoc])
  let Mid : RAMCfg numRegs → Prop := fun c => SSt w K (S + 1) tot (K.hp0 + 16) 0 c ∧ c.data.regs u3 = sc?.isSome.toNat ∧ c.data.regs u4 = 0
  have hPre := liftQEx (scan_rdBitInc_det (spec := spec) (M := M) o hbPre K S tot (K.hp0 + 16) 0
      sc?.isSome hw (fits_mono hfh (by omega)) hfS1 hsl_tag)
    (fun _ h => h) (fun _ _ _ ⟨hS, _, hu3, hu4⟩ => (⟨hS, hu3, hu4⟩ : Mid _))
  obtain ⟨hbE, hbT⟩ := ite_arms ((o + 11) + 1) ((o + 11) + 72 + 2) hbI rfl
  cases sc? with
  | none =>
    have hT : ∃ g, DetB (spec := spec) w M p ((o + 11) + 72 + 2) 0 Mid g (fun _ c' => SSt w K (S + 1) tot (K.hp0 + 16) 0 c') 0 :=
      ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [] _ hbT).mono' (fun _ _ => trivial) (fun _ _ h _ => h.1) le_rfl⟩
    have hI := iteTrue (L := 74) (Pre := Mid) hbI hT (fun _ _ hc => by simp [condHolds, hc.2.1, hc.2.2]) (fun _ _ hc => ⟨scanSt_goto _ hc.1, hc.2⟩) rfl rfl (by simp)
    exact detMonoEx (detSeqEx hPre hI rfl rfl (by omega)) (fun _ h => h) (fun _ _ _ h => by simpa [encode_opt_none, scWireLen] using h) le_rfl
  | some sc =>
    have hsc_len : (BitCodec.encode (some sc)).length = 801 := by
      rw [encode_opt_some, List.length_append, List.length_singleton, encode_senderChain_eq,
        List.length_append, List.length_append, List.length_append, encode_pk_len, encode_privKey_len, encode_bv_length, encode_bv_length]
    have hsl_idx : SliceAt w K.m0 K.a_g K.hp0 (S + 769) (BitCodec.encode sc.chainKey.index) := by
      rw [encode_opt_some, encode_senderChain_eq] at hsl
      have h1 := hsl.left.right; simp only [List.length_singleton] at h1
      simpa [encode_pk_len, encode_privKey_len, encode_bv_length, Nat.add_assoc] using h1.right.right.right
    have hf801 : Fits w (S + 801) := fits_mono hsl.1 (by rw [List.length_append, hsc_len]; omega)
    obtain ⟨hbE_pre, hbE_rest⟩ := blockAt_split (o + 19)
      (a := const256 u5 ++ [.const u2 3, .bin .mul u5 u5 u2, .bin .add xS xS u5])
      (b := rdKCode 4 8 ++ const32 u5 ++ [.bin .add xS xS u5, .copy xA u3] ++
        u32FldLenCode (o + 52) ++ constByte u2 107#8 ++ [.bin .add u3 u3 u2] ++ addTot u3 ++ ldScr 1 xA)
      hbE (by simp only [scSomeArm, List.append_assoc])
    have h0 : ∃ g, DetB (spec := spec) w M p (o + 12) 7 Mid g (fun _ c1 => SSt w K (S + 769) tot (K.hp0 + 16) 0 c1) 7 :=
      aStr hbE_pre (fun _ ⟨hS, _, _⟩ => by det_simp [const256, hS.2.2.2.2.2.2.1]; and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hf801 (by omega))
        (fun _ ⟨hS, _, _⟩ => scanSt_avoid_noStore hS (by rfl) (by rfl) (by det_simp [const256, hS.2.2.2.2.2.2.1]))
    have hu32_sc := u32FldLen_le_6 sc.chainKey.index.isLt
    have hRest := scan_rd32_addByteTot_det (spec := spec) (M := M) (o + 19) 107#8 hbE_rest K
      (S + 769) tot (K.hp0 + 16) 0 sc.chainKey.index hw hfh
      (by simpa only [show S + 769 + 32 = S + 801 by omega] using hf801)
      (fits_mono htot_fit (by simp only [BitVec.toNat_ofNat]; omega)) hsl_idx
    have hI := iteFalse (L := 74) (Pre := Mid) hbI (fun _ _ h => scanSt_goto _ h)
      (detSeqEx (l := 72) (t := 140) h0 hRest (by omega) (by omega) (by omega))
      (fun _ _ hc => by simp [condHolds, hc.2.1, hc.2.2]) (fun _ _ hc => ⟨scanSt_goto _ hc.1, hc.2⟩) rfl rfl (by simp)
    exact detMonoEx (detSeqEx hPre hI rfl rfl (by omega)) (fun _ h => h) (fun _ _ _ h => by
      rw [show S + 769 + 32 = S + (BitCodec.encode (some sc)).length by rw [hsc_len],
        show tot + (u32FldLen sc.chainKey.index.toNat + (107#8 : BitVec 8).toNat) = tot + scWireLen (some sc) by
          simp only [scWireLen, BitVec.toNat_ofNat]; omega] at h; exact h) le_rfl

/-- Time upper bound of `mkScanLoop` on `mks`. -/
@[expose] def mkScanTime : List MessageKeyGenerator → Nat
  | [] => 1
  | mk :: mks => (15 * mk.seed.length + 340) + mkScanTime mks

set_option linter.unusedSimpArgs false in
private theorem mkScanLoop_det (oM : Nat) (hbM : BlockAt p oM (mkScanLoop oM))
    (K : ScanCtx) (hp1 tot p_rc rcCnt : Nat) (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) :
    ∀ (mks : List MessageKeyGenerator) (S p_mk rcAcc : Nat) (tail : List Bool) (m_above : Nat → Nat),
      K.hp0 + 16 ≤ p_rc → p_rc + 3 ≤ p_mk → p_mk + 2 * mks.length ≤ hp1 →
      Fits w (rcAcc + (mks.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten.length) →
      SliceAt w K.m0 K.a_g K.hp0 S (BitCodec.encode mks ++ tail) →
      ∃ gM, DetB (spec := spec) w M p oM 162
        (fun c => SSt w K S tot p_mk rcCnt c ∧ c.data.mem (K.hp0 + 0) = rcAcc ∧ c.data.mem (K.hp0 + 7) = p_rc ∧
          c.data.regs u3 = (if mks.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0 ∧
          (∀ x, K.hp0 + 16 ≤ x → x < p_mk → c.data.mem x = m_above x))
        gM
        (fun _ c' => SSt w K (S + (BitCodec.encode mks).length - 1) tot (p_mk + 2 * mks.length) rcCnt c' ∧
          c'.data.mem (K.hp0 + 0) = rcAcc + (mks.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten.length ∧
          c'.data.mem (K.hp0 + 7) = p_rc ∧ MkTableAt c'.data.mem p_mk mks ∧
          (∀ x, K.hp0 + 16 ≤ x → x < p_mk → c'.data.mem x = m_above x))
        (mkScanTime mks)
  | [], S, p_mk, rcAcc, tail, m_above, _, _, _, _, _ => by
    obtain ⟨hbr, _, _⟩ := loop_parts 160 hbM
    exact detMonoEx (det_loop_done (spec := spec) (w := w) (M := M) (p := p) (.eq u3 u4)
      (fun c => SSt w K S tot p_mk rcCnt c ∧ c.data.mem (K.hp0 + 0) = rcAcc ∧ c.data.mem (K.hp0 + 7) = p_rc ∧
        c.data.regs u3 = 0 ∧ c.data.regs u4 = 0 ∧ (∀ x, K.hp0 + 16 ≤ x → x < p_mk → c.data.mem x = m_above x))
      hbr (fun _ _ h => ⟨scanSt_goto _ h.1, h.2⟩) (fun _ _ hc => by simp [condHolds, hc.2.2.2.1, hc.2.2.2.2.1]))
      (fun _ h => h) (fun _ _ _ ⟨hS, hm0', hm7, _, _, hab⟩ => ⟨by simpa [encode_list_nil] using hS, by simpa using hm0', hm7, trivial, hab⟩) le_rfl
  | mk :: mks, S, p_mk, rcAcc, tail, m_above, hp_rc, hrc_mk, hmk_hp1, hrc_fit, hsl => by
    have hfp_fit : Fits w K.hp0 := fits_mono hfh1 (by omega)
    obtain ⟨hbr, hbB, hj⟩ := loop_parts 160 hbM
    set oB := oM + 1; set S_seed := S + 1; set S_ctr := S_seed + 9 * mk.seed.length + 1; set S_next := S_ctr + 32
    have hmk_enc_len : (BitCodec.encode mk).length = 9 * mk.seed.length + 33 := by
      rw [encode_messageKey_eq, List.length_append, List.length_append, fl_length, List.length_singleton, encode_bv_length]
    have hS_next_eq : S_next = S + 1 + (BitCodec.encode mk).length := by rw [hmk_enc_len]; dsimp only [S_next, S_ctr, S_seed]; omega
    have hsl_cons : SliceAt w K.m0 K.a_g K.hp0 (S + 1) (BitCodec.encode mk ++ (BitCodec.encode mks ++ tail)) := by
      rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl; simpa using hsl.right
    have hsl_seed : SliceAt w K.m0 K.a_g K.hp0 S_seed (fl mk.seed ++ [false]) := by
      rw [encode_messageKey_eq, List.append_assoc] at hsl_cons; exact hsl_cons.left
    have hsl_ctr : SliceAt w K.m0 K.a_g K.hp0 S_ctr (BitCodec.encode mk.counter) := by
      rw [encode_messageKey_eq, List.append_assoc] at hsl_cons
      have h1 := hsl_cons.right; simp only [List.length_append, fl_length, List.length_singleton] at h1; exact h1.left
    have hsl_mks : SliceAt w K.m0 K.a_g K.hp0 S_next (BitCodec.encode mks ++ tail) := by
      have h1 := hsl_cons.right; rwa [← hS_next_eq] at h1
    have hsl_next_tag : SliceAt w K.m0 K.a_g K.hp0 S_next [!mks.isEmpty] := by
      cases hmks : mks with
      | nil => rw [hmks, encode_list_nil] at hsl_mks; simpa using hsl_mks.left
      | cons m2 r2 => rw [hmks, encode_list_cons, List.append_assoc] at hsl_mks; simpa using hsl_mks.left
    have hseed_fit20 : Fits w (mk.seed.length + 20) := by
      have hf := hsl_seed.1; simp only [List.length_append, fl_length, List.length_singleton] at hf
      have h2_64 : (2 : Nat) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
      unfold Fits at hf ⊢; omega
    set mkBodyL := (mkWireBody mk).length; set mkFldL := (lenFld 0x22#8 (mkWireBody mk)).length
    have hmkFldL_eq : mkFldL = 1 + lebLen (mkBodyL % 2 ^ 64) + mkBodyL := lenFld_length _ _
    let m_above' : Nat → Nat := Function.update (Function.update m_above p_mk mkBodyL) (p_mk + 1) mk.seed.length
    obtain ⟨hb0, hbm1⟩ := blockAt_split (oB + 2) (a := [.const u5 1, .bin .add xS xS u5])
      (b := scan1BytesCode (oB + 2) ++ (rdKCode 4 8 ++ ((const32 u5 ++ [.bin .add xS xS u5]) ++
        (mkBodyLenCode (oB + 61) ++ ((ldScr 6 u1 ++
          [.store u1 xF, .const u4 1, .bin .add u2 u1 u4, .store u2 xE, .const u4 2, .bin .add u1 u1 u4] ++ stScr 6 u1 ++ [.copy xA xF]) ++
          ((maskMod64XACode ++ lebLenCode (oB + 128)) ++
            (([.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xF] ++ ldScr 0 u1 ++ [.bin .add u1 u1 u3] ++ stScr 0 u1 ++ ldScr 1 xA) ++ rdBitCode)))))))
      hbB (by simp only [mkScanBody, List.append_assoc])
    obtain ⟨hbScan, hbm2⟩ := blockAt_split (oB + 29) hbm1 rfl
    obtain ⟨hbRd, hbm3⟩ := blockAt_split (oB + 56) hbm2 rfl
    obtain ⟨hbAdv32, hbm4⟩ := blockAt_split (oB + 61) hbm3 rfl
    obtain ⟨hbMkL, hbm5⟩ := blockAt_split (oB + 106) hbm4 rfl
    obtain ⟨hbSt0, hbm6⟩ := blockAt_split (oB + 119) hbm5 rfl
    obtain ⟨hbMLeb, hbm7⟩ := blockAt_split (oB + 138) hbm6 rfl
    obtain ⟨hbEnd, hbPrb⟩ := blockAt_split (oB + 151) hbm7 rfl
    let Pre1 : RAMCfg numRegs → Prop := fun c =>
      SSt w K S tot p_mk rcCnt c ∧ c.data.mem (K.hp0 + 0) = rcAcc ∧ c.data.mem (K.hp0 + 7) = p_rc ∧
      c.data.regs u3 = 1 ∧ c.data.regs u4 = 0 ∧ (∀ x, K.hp0 + 16 ≤ x → x < p_mk → c.data.mem x = m_above x)
    let Mid1 : RAMCfg numRegs → Prop := fun c =>
      SSt w K S_next tot (p_mk + 2) rcCnt c ∧ c.data.mem (K.hp0 + 0) = rcAcc + mkFldL ∧ c.data.mem (K.hp0 + 7) = p_rc ∧
      c.data.regs u3 = (if mks.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0 ∧
      (∀ x, K.hp0 + 16 ≤ x → x < p_mk + 2 → c.data.mem x = m_above' x)
    have hOne : ∃ g1, DetB (spec := spec) w M p oB 160 Pre1 g1 (fun _ c1 => Mid1 c1) (15 * mk.seed.length + 338) :=
      detParamWit (fun c => c.data.mem) fun _ ⟨cw, ⟨hSw, hm0w, hm7w, _, _, habw⟩, hm_eq⟩ => by
        subst hm_eq
        let mem_st := Function.update (Function.update (Function.update cw.data.mem p_mk mkBodyL) (p_mk + 1) mk.seed.length) (K.hp0 + 6) (p_mk + 2)
        have hm_st_scr : ∀ k, k < 16 → k ≠ 6 → mem_st (K.hp0 + k) = cw.data.mem (K.hp0 + k) := fun k hk h6 => by
          simp only [mem_st, Function.update_apply, show K.hp0 + k ≠ K.hp0 + 6 by omega,
            show K.hp0 + k ≠ p_mk + 1 by omega, show K.hp0 + k ≠ p_mk by omega, ↓reduceIte]
        have hm0_st : mem_st K.hp0 = rcAcc := by simpa using (hm_st_scr 0 (by decide) (by decide)).trans hm0w
        have h0 : ∃ g, DetB (spec := spec) w M p oB 2 (fun c => Pre1 c ∧ c.data.mem = cw.data.mem) g
            (fun _ c1 => SSt w K S_seed tot p_mk rcCnt c1 ∧ c1.data.mem = cw.data.mem) 2 :=
          aStr hb0 (fun _ ⟨⟨hS, _⟩, _⟩ => by det_simp [hS.2.2.2.2.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hsl_seed.1 (by omega)⟩)
            (fun _ ⟨⟨hS, _⟩, hmc⟩ => ⟨scanSt_avoid_noStore hS (by rfl) (by rfl) (by det_simp [hS.2.2.2.2.2.2.1, S_seed]), hmc⟩)
        have h1 := liftQEx (scan_scan1Bytes_det (spec := spec) (M := M) (oB + 2) hbScan K.a_g S_seed K.hp0 K.q0 K.m0 mk.seed hw hfp_fit hsl_seed)
          (Pre' := fun c1 => SSt w K S_seed tot p_mk rcCnt c1 ∧ c1.data.mem = cw.data.mem)
          (Post := fun c2 => SSt w K S_ctr tot p_mk rcCnt c2 ∧ c2.data.mem = cw.data.mem ∧ c2.data.regs xE = mk.seed.length)
          (fun _ ⟨hS, _⟩ => ⟨hS.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩)
          (fun _ _ ⟨hS, hmc⟩ ⟨hq, hm, hxS, hxE, hK⟩ =>
            ⟨scanSt_of_mem_eq hS hq hm ((hK regFp (by decide) (by decide) (by decide)).trans hS.2.1)
              ((hK regHp (by decide) (by decide) (by decide)).trans hS.2.2.1)
              ((hK xW (by decide) (by decide) (by decide)).trans hS.2.2.2.1)
              ((hK xMask (by decide) (by decide) (by decide)).trans hS.2.2.2.2.1)
              ((hK xA (by decide) (by decide) (by decide)).trans hS.2.2.2.2.2.1) hxS, hm.trans hmc, hxE⟩)
        have h2a := detLiftEx (rdK_det (spec := spec) (M := M) (oB + 29) 4 8 hbRd K.a_g S_ctr hw
            (by decide) (by decide) (by decide) (hsl_ctr.fits_addr1 (by rw [encode_bv_length]; decide) hfp_fit)
            (fits_mono hsl_ctr.1 (by omega)))
          (Pre' := fun c2 => SSt w K S_ctr tot p_mk rcCnt c2 ∧ c2.data.mem = cw.data.mem ∧ c2.data.regs xE = mk.seed.length)
          (Post := fun c => SSt w K S_ctr tot p_mk rcCnt c ∧ c.data.mem = cw.data.mem ∧ c.data.regs xE = mk.seed.length ∧ c.data.regs u3 = mk.counter.toNat)
          (fun _ ⟨hS, _, _⟩ => ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1⟩)
          (fun _ _ ⟨hS, hmc, hxE⟩ ⟨hq, hm, hK, hu3⟩ =>
            ⟨scanSt_of_mem_eq hS (hq.trans hS.1) hm ((hK regFp (by decide)).trans hS.2.1)
              ((hK regHp (by decide)).trans hS.2.2.1) ((hK xW (by decide)).trans hS.2.2.2.1)
              ((hK xMask (by decide)).trans hS.2.2.2.2.1) ((hK xA (by decide)).trans hS.2.2.2.2.2.1)
              ((hK xS (by decide)).trans hS.2.2.2.2.2.2.1), hm.trans hmc,
             (hK xE (by decide)).trans hxE, hu3.trans (rd32_of_slice hw mk.counter (hsl_ctr.ext_mem hS.2.2.2.2.2.2.2.1))⟩)
        have h2b : ∃ g, DetB (spec := spec) w M p (oB + 56) 5
            (fun c => SSt w K S_ctr tot p_mk rcCnt c ∧ c.data.mem = cw.data.mem ∧ c.data.regs xE = mk.seed.length ∧ c.data.regs u3 = mk.counter.toNat) g
            (fun _ c3 => SSt w K S_next tot p_mk rcCnt c3 ∧ c3.data.mem = cw.data.mem ∧ c3.data.regs xE = mk.seed.length ∧ c3.data.regs u3 = mk.counter.toNat) 5 :=
          aStr hbAdv32 (fun _ ⟨hS, _, _, _⟩ => by det_simp [const32, hS.2.2.2.2.2.2.1]; and_intros <;> first | exact fits_64 hw (by decide) | exact by simpa [S_next] using hsl_ctr.1)
            (fun c ⟨hS, hmc, hxE, hu3⟩ => ⟨scanSt_avoid_noStore hS (by rfl) (by rfl) (by det_simp [const32, hS.2.2.2.2.2.2.1, S_next]),
              (execs_noStore _ c (by rfl)).trans hmc, (execs_avoidReg xE _ c (by rfl)).trans hxE, (execs_avoidReg u3 _ c (by rfl)).trans hu3⟩)
        have h3 := liftQEx (mkBodyLen_det (spec := spec) (M := M) (oB + 61) hbMkL mk hw hseed_fit20)
          (Pre' := fun c3 => SSt w K S_next tot p_mk rcCnt c3 ∧ c3.data.mem = cw.data.mem ∧ c3.data.regs xE = mk.seed.length ∧ c3.data.regs u3 = mk.counter.toNat)
          (Post := fun c4 => BRegs w K cw.data.mem S_next c4 ∧ c4.data.regs xE = mk.seed.length ∧ c4.data.regs xF = mkBodyL)
          (fun _ ⟨_, _, hxE, hu3⟩ => ⟨hu3, hxE⟩)
          (fun _ _ ⟨hS, hmc, _, _⟩ ⟨hq, hm, hxF, hxE, hK⟩ =>
            ⟨⟨hq.trans hS.1, hm.trans hmc, (hK regFp (by decide) (by decide) (by decide)).trans hS.2.1,
              (hK regHp (by decide) (by decide) (by decide)).trans hS.2.2.1,
              (hK xW (by decide) (by decide) (by decide)).trans hS.2.2.2.1,
              (hK xMask (by decide) (by decide) (by decide)).trans hS.2.2.2.2.1,
              (hK xS (by decide) (by decide) (by decide)).trans hS.2.2.2.2.2.2.1⟩, hxE, hxF⟩)
        have h4a : ∃ g, DetB (spec := spec) w M p (oB + 106) 13
            (fun c4 => BRegs w K cw.data.mem S_next c4 ∧ c4.data.regs xE = mk.seed.length ∧ c4.data.regs xF = mkBodyL) g
            (fun _ c4' => BRegs w K mem_st S_next c4' ∧ c4'.data.regs xF = mkBodyL ∧ c4'.data.regs xA = mkBodyL) 13 :=
          aStr hbSt0 (fun _ ⟨⟨_, hmc, _, hHp, _⟩, _, hxF⟩ => by
              det_simp [ldScr, stScr, hmc, hHp, hSw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hxF]
              and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hfh1 (by simp only [List.length_cons] at hmk_hp1; omega))
            (fun c4 ⟨hB, hxE, hxF⟩ =>
              ⟨bRegs_avoid hB (by rfl) (by det_simp [ldScr, stScr, hB.2.1, hB.2.2.2.1, hSw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hxF, hxE]; rfl),
               (execs_avoidReg xF _ c4 (by rfl)).trans hxF, by det_simp [ldScr, stScr, hxF]⟩)
        have h4b := bRegs_pureLen (K := K) (m := mem_st) (S := S_next) (vF := mkBodyL)
          (scan_maskLeb_det (spec := spec) (M := M) (oB + 119) hbMLeb mkBodyL K.q0 hw)
        have hleb10 := lebLen_mod64 mkBodyL
        have hmkFld_fit : Fits w (rcAcc + mkFldL) := fits_mono hrc_fit (by simp only [List.map_cons, List.flatten_cons, List.length_append]; omega)
        have h5a : ∃ g, DetB (spec := spec) w M p (oB + 138) 13
            (fun c6 => BRegs w K mem_st S_next c6 ∧ c6.data.regs xF = mkBodyL ∧ c6.data.regs u3 = lebLen (mkBodyL % 2 ^ 64)) g
            (fun _ c6' => SSt w K S_next tot (p_mk + 2) rcCnt c6' ∧
              c6'.data.mem (K.hp0 + 0) = rcAcc + mkFldL ∧ c6'.data.mem (K.hp0 + 7) = p_rc ∧
              (∀ x, K.hp0 + 16 ≤ x → x < p_mk + 2 → c6'.data.mem x = m_above' x)) 13 :=
          aStr hbEnd (fun _ ⟨⟨_, hms, _, hHp, _⟩, hxF, hu3⟩ => by
              det_simp [ldScr, stScr, hms, hu3, hHp, hxF, hm0_st, Nat.add_zero]
              and_intros <;> first | exact fits_64 hw (by decide) | exact fits_64 hw (by omega) | exact fits_mono hfh1 (by omega) | exact fits_mono hmkFld_fit (by rw [hmkFldL_eq]; omega))
            (fun c6 ⟨hB, hxF, hu3⟩ => by
              have hm1_st : mem_st (K.hp0 + 1) = K.a_g := (hm_st_scr 1 (by decide) (by decide)).trans hSw.2.2.2.2.2.2.2.2.1
              let cEnd := [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xF] ++ ldScr 0 u1 ++ [.bin .add u1 u1 u3] ++ stScr 0 u1 ++ ldScr 1 xA
              have hmem : (execs cEnd c6).data.mem = Function.update mem_st K.hp0 (rcAcc + mkFldL) := by
                det_simp [cEnd, ldScr, stScr, hB.2.1, hu3, hB.2.2.2.1, hxF, hm0_st, Nat.add_zero]; congr 1; rw [hmkFldL_eq]; omega
              have hB' := bRegs_avoid hB (by rfl) hmem
              exact ⟨scanSt_upd hSw hB'.1 hB'.2.2.1 hB'.2.2.2.1 hB'.2.2.2.2.1 hB'.2.2.2.2.2.1
                  (by det_simp [cEnd, ldScr, stScr, hB.2.1, hB.2.2.2.1, Nat.add_zero, show K.hp0 + 1 ≠ K.hp0 by omega, hm1_st]) hB'.2.2.2.2.2.2
                  (fun z hz h0 _ h6 _ _ _ => by rw [hmem, Function.update_of_ne h0]; simp only [mem_st, Function.update_apply, h6, show z ≠ p_mk + 1 by omega, show z ≠ p_mk by omega, ↓reduceIte])
                  (by rw [hmem, Function.update_of_ne (by omega)]; exact (hm_st_scr 3 (by decide) (by decide)).trans hSw.2.2.2.2.2.2.2.2.2.2.1)
                  (by rw [hmem, Function.update_of_ne (by omega)]; simp [mem_st])
                  (by rw [hmem, Function.update_of_ne (by omega)]; exact (hm_st_scr 15 (by decide) (by decide)).trans hSw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2),
                by rw [hmem]; simp,
                by rw [hmem, Function.update_of_ne (by omega)]; exact (hm_st_scr 7 (by decide) (by decide)).trans hm7w,
                fun x hx1 hx2 => by
                  rw [hmem, Function.update_of_ne (by omega)]
                  simp only [mem_st, m_above', Function.update_apply, show x ≠ K.hp0 + 6 by omega, ↓reduceIte]
                  split_ifs <;> first | rfl | exact habw x hx1 (by omega)⟩)
        have hb_ite : (!mks.isEmpty).toNat = (if mks.isEmpty then 0 else 1) := by cases mks <;> rfl
        have h5b := detLiftEx (scan_rdBit_det (spec := spec) (M := M) (oB + 151) hbPrb K S_next tot
            (p_mk + 2) rcCnt (!mks.isEmpty) hw hfp_fit (fits_mono hsl_next_tag.1 (by omega)) hsl_next_tag)
          (Pre' := fun c6' => SSt w K S_next tot (p_mk + 2) rcCnt c6' ∧
            c6'.data.mem (K.hp0 + 0) = rcAcc + mkFldL ∧ c6'.data.mem (K.hp0 + 7) = p_rc ∧
            (∀ x, K.hp0 + 16 ≤ x → x < p_mk + 2 → c6'.data.mem x = m_above' x))
          (Post := Mid1) (fun _ h => h.1)
          (fun _ _ ⟨_, hm0', hm7', hab'⟩ ⟨hS', hm', hu3, hu4, _⟩ =>
            ⟨hS', (congrFun hm' _).trans hm0', (congrFun hm' _).trans hm7', hu3.trans hb_ite, hu4,
             fun x h1 h2 => (congrFun hm' x).trans (hab' x h1 h2)⟩)
        exact detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx h0 h1) h2a) h2b) h3) h4a) h4b)
          (detSeqEx h5a h5b) (by omega) (by omega) (by omega)
    obtain ⟨g1, hg1⟩ := hOne
    obtain ⟨g2, hg2⟩ := mkScanLoop_det oM hbM K hp1 tot p_rc rcCnt hw hfh1
      mks S_next (p_mk + 2) (rcAcc + mkFldL) tail m_above'
      hp_rc (by omega) (by simp only [List.length_cons] at hmk_hp1; omega)
      (by simpa only [List.map_cons, List.flatten_cons, List.length_append, Nat.add_assoc] using hrc_fit) hsl_mks
    obtain ⟨gAll, hgAll⟩ := det_loop_step (spec := spec) (w := w) (M := M) (p := p) (.eq u3 u4) Pre1 Mid1
      (fun c' => SSt w K (S_next + (BitCodec.encode mks).length - 1) tot (p_mk + 2 + 2 * mks.length) rcCnt c' ∧
        c'.data.mem (K.hp0 + 0) = rcAcc + mkFldL + (mks.map fun m => lenFld 0x22#8 (mkWireBody m)).flatten.length ∧
        c'.data.mem (K.hp0 + 7) = p_rc ∧ MkTableAt c'.data.mem (p_mk + 2) mks ∧
        (∀ x, K.hp0 + 16 ≤ x → x < p_mk + 2 → c'.data.mem x = m_above' x))
      hbr hj (fun _ _ h => ⟨scanSt_goto _ h.1, h.2⟩) (fun _ _ h => ⟨scanSt_goto _ h.1, h.2⟩)
      (fun _ _ hc => by simp [condHolds, hc.2.2.2.1, hc.2.2.2.2.1]) hg1 hg2
    refine ⟨_, hgAll.mono' (fun _ hc => hc) (fun _ _ _ ⟨hS', hm0', hm7', hmk_rest, hab'⟩ => ?_) (by simp only [mkScanTime]; omega)⟩
    have hpos_mks : 1 ≤ (BitCodec.encode mks).length := by cases mks <;> simp [encode_list_nil, encode_list_cons]
    have hS_end : S_next + (BitCodec.encode mks).length - 1 = S + (BitCodec.encode (mk :: mks)).length - 1 := by
      rw [hS_next_eq, encode_list_cons, List.length_append, List.length_append, List.length_singleton]; omega
    have hp_end : p_mk + 2 + 2 * mks.length = p_mk + 2 * (mk :: mks).length := by simp only [List.length_cons]; omega
    rw [hS_end, hp_end] at hS'
    refine ⟨hS', by simpa only [List.map_cons, List.flatten_cons, List.length_append, ← Nat.add_assoc] using hm0', hm7',
      ⟨by simpa [m_above', Function.update_apply, show p_mk ≠ p_mk + 1 by omega] using hab' p_mk (by omega) (by omega),
       by simpa [m_above'] using hab' (p_mk + 1) (by omega) (by omega), hmk_rest⟩,
      fun x hx1 hx2 => by
        simpa [m_above', Function.update_apply, show x ≠ p_mk + 1 by omega, show x ≠ p_mk by omega] using hab' x hx1 (by omega)⟩

/-- Pure memory transformer matching `mkScanLoop`'s metadata writes on `[p, p + 2 * mks.length)`. -/
@[expose] def writeMkTbl (m : Nat → Nat) : Nat → List MessageKeyGenerator → (Nat → Nat)
  | _, [] => m
  | p, mk :: mks =>
    writeMkTbl (Function.update (Function.update m p (mkWireBody mk).length) (p + 1) mk.seed.length) (p + 2) mks

set_option linter.unusedSimpArgs false in
private theorem writeMkTbl_lt (m : Nat → Nat) :
    ∀ (p : Nat) (mks : List MessageKeyGenerator) (x : Nat), x < p → writeMkTbl m p mks x = m x
  | _, [], _, _ => rfl
  | p, _ :: mks, x, hx => by
    rw [writeMkTbl, writeMkTbl_lt _ (p + 2) mks x (by omega)]
    simp [Function.update_apply, show x ≠ p + 1 by omega, show x ≠ p by omega]

set_option linter.unusedSimpArgs false in
private theorem writeMkTbl_mkTableAt (p : Nat) (mks : List MessageKeyGenerator) (m : Nat → Nat) :
    MkTableAt (writeMkTbl m p mks) p mks := by
  induction mks generalizing p m with
  | nil => trivial
  | cons mk mks ih =>
    simp only [writeMkTbl, MkTableAt]
    exact ⟨by rw [writeMkTbl_lt _ (p + 2) mks p (by omega)]; simp [Function.update_apply, show p ≠ p + 1 by omega],
      by rw [writeMkTbl_lt _ (p + 2) mks (p + 1) (by omega)]; simp [Function.update_apply], ih (p + 2) _⟩

set_option linter.unusedSimpArgs false in
private theorem mkScan_mem_eq :
    ∀ (p_mk : Nat) (mks : List MessageKeyGenerator) (m m_above : Nat → Nat),
      MkTableAt m p_mk mks → ∀ x, p_mk ≤ x → x < p_mk + 2 * mks.length → m x = writeMkTbl m_above p_mk mks x
  | _, [], _, _, _, _, hx1, hx2 => by simp at hx2; omega
  | p_mk, mk :: mks, m, m_above, ⟨hm0, hm1, hrest⟩, x, hx1, hx2 => by
    simp only [writeMkTbl]
    by_cases hx_lt : x < p_mk + 2
    · rw [writeMkTbl_lt _ (p_mk + 2) mks x hx_lt]
      by_cases hx1' : x = p_mk + 1
      · rw [hx1']; simp [hm1]
      · rw [show x = p_mk by omega]; simp [Function.update_apply, show p_mk ≠ p_mk + 1 by omega, hm0]
    · exact mkScan_mem_eq (p_mk + 2) mks m _ hrest x (by omega) (by simp only [List.length_cons] at hx2; omega)

/-- Time upper bound of `rcScanLoop` on `rcs`. -/
@[expose] def rcScanTime : List ReceiverChain → Nat
  | [] => 1
  | rc :: rcs => (400 + mkScanTime rc.messageKeys) + rcScanTime rcs

private def ckWireLen : Option ChainKey → Nat
  | none => 0
  | some ck => 36 + u32FldLen ck.index.toNat

private theorem rcHead_det (oR : Nat) (hbHead : BlockAt p oR rcHeadCode)
    (K : ScanCtx) (hp1 : Nat) (m_above : Nat → Nat) (S p_rc tot rcCnt : Nat) (ckIsSome : Bool)
    (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hp_rc : K.hp0 + 16 ≤ p_rc) (hp3_le : p_rc + 3 ≤ hp1)
    (hcnt1_fit : Fits w (rcCnt + 1)) (hsl_ck_tag : SliceAt w K.m0 K.a_g K.hp0 (S + 257) [ckIsSome]) :
    let m_pre_mk := Function.update m_above (p_rc + 1) (S + 1)
    ∃ gH, DetB (spec := spec) w M p oR 49
      (fun c => SSt w K S tot p_rc rcCnt c ∧ c.data.regs u3 = 1 ∧ c.data.regs u4 = 0 ∧
        (∀ x, K.hp0 + 16 ≤ x → x < p_rc → c.data.mem x = m_above x)) gH
      (fun _ c => SSt w K (S + 258) tot (p_rc + 3) (rcCnt + 1) c ∧
        c.data.mem (K.hp0 + 0) = 35 ∧ c.data.mem (K.hp0 + 7) = p_rc ∧
        c.data.regs u3 = ckIsSome.toNat ∧ c.data.regs u4 = 0 ∧
        (∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c.data.mem x = m_pre_mk x)) 49 := by
  set m_pre_mk := Function.update m_above (p_rc + 1) (S + 1)
  let cHa : List (RAMInstr numRegs) := ldScr 6 u1 ++ stScr 7 u1 ++ [.const u4 1, .bin .add u2 xS u4, .bin .add u3 u1 u4, .store u3 u2,
    .const u4 3, .bin .add u1 u1 u4] ++ stScr 6 u1
  let cHb : List (RAMInstr numRegs) := ldScr 15 u1 ++ [.const u4 1, .bin .add u1 u1 u4] ++ stScr 15 u1 ++ constByte u1 35#8 ++ stScr 0 u1 ++
    const256 u5 ++ [.const u4 1, .bin .add u5 u5 u4, .bin .add xS xS u5]
  obtain ⟨hbH0a, hbH0m⟩ := blockAt_split (oR + 15) (a := cHa) (b := cHb ++ (rdBitCode ++ [.const u5 1, .bin .add xS xS u5]))
    hbHead (by simp only [rcHeadCode, cHa, cHb, List.append_assoc]) (by simp [cHa, ldScr, stScr])
  obtain ⟨hbH0b, hbHRest⟩ := blockAt_split (oR + 38) hbH0m rfl (by simp [cHb, ldScr, stScr, constByte, const256])
  let MidHa (c : RAMCfg numRegs) : Prop :=
    SSt w K S tot (p_rc + 3) rcCnt c ∧ c.data.mem (K.hp0 + 7) = p_rc ∧
    (∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c.data.mem x = m_pre_mk x)
  have hH0a : ∃ g, DetB (spec := spec) w M p oR 15
      (fun c => SSt w K S tot p_rc rcCnt c ∧ c.data.regs u3 = 1 ∧ c.data.regs u4 = 0 ∧ (∀ x, K.hp0 + 16 ≤ x → x < p_rc → c.data.mem x = m_above x)) g
      (fun _ c1 => MidHa c1) 15 :=
    aStr hbH0a (fun _ ⟨hS, _, _, _⟩ => by
        det_simp [cHa, ldScr, stScr, hS.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        and_intros <;> (first | exact fits_64 hw (by decide) | exact fits_mono hfh1 (by omega) | exact fits_mono hsl_ck_tag.1 (by omega)))
      (fun c ⟨hS, _, _, hab⟩ => by
        have hmem : (execs cHa c).data.mem =
            Function.update (Function.update (Function.update c.data.mem (K.hp0 + 7) p_rc) (p_rc + 1) (S + 1)) (K.hp0 + 6) (p_rc + 3) := by
          det_simp [cHa, ldScr, stScr, hS.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact ⟨scanSt_avoid_upd hS (by rfl) ((execs_avoidReg xS cHa c (by rfl)).trans hS.2.2.2.2.2.2.1)
            (fun z hz _ _ h6 h7 _ _ => by rw [hmem]; simp only [Function.update_apply]; split_ifs <;> omega)
            (by rw [hmem]; simp (discharger := omega) only [Function.update_of_ne]; exact hS.2.2.2.2.2.2.2.2.2.2.1)
            (by rw [hmem, Function.update_self])
            (by rw [hmem]; simp (discharger := omega) only [Function.update_of_ne]; exact hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2),
          by rw [hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self],
          fun x hx1 hx2 hne0 hne2 => by
            rw [hmem]; simp only [m_pre_mk, Function.update_apply]
            split_ifs <;> first | omega | rfl | exact hab x hx1 (by omega)⟩) (by simp [cHa, ldScr, stScr])
  have hH0b : ∃ g, DetB (spec := spec) w M p (oR + 15) 23 MidHa g
      (fun _ c1 => SSt w K (S + 257) tot (p_rc + 3) (rcCnt + 1) c1 ∧ c1.data.mem (K.hp0 + 0) = 35 ∧ c1.data.mem (K.hp0 + 7) = p_rc ∧
        (∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c1.data.mem x = m_pre_mk x)) 23 :=
    aStr hbH0b (fun _ ⟨hS, _, _⟩ => by
        det_simp [cHb, ldScr, stScr, constByte, constByte_eval, const256, hS.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        and_intros <;> (first | exact fits_64 hw (by decide) | exact fits_mono hfh1 (by omega) | exact fits_mono hsl_ck_tag.1 (by omega) | exact hcnt1_fit))
      (fun c ⟨hS, hm7, hab⟩ => by
        have hmem : (execs cHb c).data.mem = Function.update (Function.update c.data.mem (K.hp0 + 15) (rcCnt + 1)) K.hp0 35 := by
          det_simp [cHb, ldScr, stScr, constByte, constByte_val, const256,
            show (35#8 : BitVec 8).toNat = 35 from rfl, show (35 / 16) <<< 4 + 35 % 16 = 35 from rfl,
            hS.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, Nat.add_zero]
        exact ⟨scanSt_avoid_upd hS (by rfl)
            (by det_simp [cHb, ldScr, stScr, constByte, const256, hS.2.2.2.2.2.2.1])
            (fun z _ h0 _ _ _ _ h15 => by rw [hmem, Function.update_of_ne h0, Function.update_of_ne h15])
            (by rw [hmem]; simp (discharger := omega) only [Function.update_of_ne]; exact hS.2.2.2.2.2.2.2.2.2.2.1)
            (by rw [hmem]; simp (discharger := omega) only [Function.update_of_ne]; exact hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (by rw [hmem]; simp (discharger := omega) only [Function.update_of_ne, Function.update_self]),
          by rw [hmem]; simp, by rw [hmem]; simp (discharger := omega) only [Function.update_of_ne]; exact hm7,
          fun x hx1 hx2 hne0 hne2 => by rw [hmem]; simp (discharger := omega) only [Function.update_of_ne]; exact hab x hx1 hx2 hne0 hne2⟩) (by simp [cHb, ldScr, stScr, constByte, const256])
  exact detSeqEx (detSeqEx hH0a hH0b rfl rfl le_rfl) (liftQEx (scan_rdBitInc_det (spec := spec) (M := M) (oR + 38) hbHRest K
      (S + 257) tot (p_rc + 3) (rcCnt + 1) ckIsSome hw (fits_mono hfh1 (by omega))
      (by simpa [Nat.add_assoc] using hsl_ck_tag.1) hsl_ck_tag)
    (fun _ h => h.1) (fun _ _ ⟨_, hm0', hm7', hab'⟩ ⟨hS', hm', hu3, hu4⟩ =>
      ⟨hS', (congrFun hm' _).trans hm0', (congrFun hm' _).trans hm7', hu3, hu4,
       fun x h1 h2 h3 h4 => (congrFun hm' x).trans (hab' x h1 h2 h3 h4)⟩)) rfl rfl le_rfl

private theorem rcCk_det (oI : Nat) (hbCkI : BlockAt p oI (iteCode (.eq u3 u4) (ckSomeArm (oI + 1)) [] oI))
    (K : ScanCtx) (hp1 : Nat) (m_pre_mk : Nat → Nat) (S p_rc tot rcCnt : Nat)
    (ck? : Option ChainKey) (tail : List Bool)
    (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hp_rc : K.hp0 + 16 ≤ p_rc) (hp3_le : p_rc + 3 ≤ hp1)
    (hsl_rc_body : SliceAt w K.m0 K.a_g K.hp0 (S + 257) (BitCodec.encode ck? ++ tail)) :
    let S_mks := S + 257 + (BitCodec.encode ck?).length
    ∃ gCk, DetB (spec := spec) w M p oI 72
      (fun c => SSt w K (S + 258) tot (p_rc + 3) (rcCnt + 1) c ∧ c.data.mem (K.hp0 + 0) = 35 ∧ c.data.mem (K.hp0 + 7) = p_rc ∧
        c.data.regs u3 = ck?.isSome.toNat ∧ c.data.regs u4 = 0 ∧
        (∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c.data.mem x = m_pre_mk x)) gCk
      (fun _ c => SSt w K S_mks tot (p_rc + 3) (rcCnt + 1) c ∧
        c.data.mem (K.hp0 + 0) = 35 + ckWireLen ck? ∧ c.data.mem (K.hp0 + 7) = p_rc ∧
        (∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c.data.mem x = m_pre_mk x)) 140 := by
  set S_mks := S + 257 + (BitCodec.encode ck?).length
  let MidCk : RAMCfg numRegs → Prop := fun c =>
    SSt w K (S + 258) tot (p_rc + 3) (rcCnt + 1) c ∧ c.data.mem (K.hp0 + 0) = 35 ∧ c.data.mem (K.hp0 + 7) = p_rc ∧
    c.data.regs u3 = ck?.isSome.toNat ∧ c.data.regs u4 = 0 ∧
    (∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c.data.mem x = m_pre_mk x)
  let PostCk : RAMCfg numRegs → Prop := fun c =>
    SSt w K S_mks tot (p_rc + 3) (rcCnt + 1) c ∧ c.data.mem (K.hp0 + 0) = 35 + ckWireLen ck? ∧ c.data.mem (K.hp0 + 7) = p_rc ∧
    (∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c.data.mem x = m_pre_mk x)
  obtain ⟨hbE, hbT⟩ := ite_arms (oI + 1) (oI + 70 + 2) hbCkI rfl
  cases hck : ck? with
  | none =>
    have hT : ∃ g, DetB (spec := spec) w M p (oI + 70 + 2) 0 MidCk g (fun _ c3 => PostCk c3) 0 :=
      ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [] _ hbT).mono' (fun _ _ => trivial)
        (fun _ _ ⟨hS, hm0', hm7', _, _, hab'⟩ _ =>
          ⟨by simpa [S_mks, hck, encode_opt_none, Nat.add_assoc] using hS, by simpa [ckWireLen, hck] using hm0', hm7', hab'⟩) le_rfl⟩
    exact detMonoEx (iteTrue (Pre := MidCk) hbCkI hT (fun _ _ hc => by simp [condHolds, hc.2.2.2.1, hc.2.2.2.2.1, hck])
        (fun _ _ hc => ⟨scanSt_goto _ hc.1, hc.2⟩) rfl rfl (by simp))
      (fun _ h => by dsimp only [MidCk]; rwa [hck]) (fun _ _ _ h => by dsimp only [PostCk] at h; rwa [hck] at h) (by omega)
  | some ck =>
    have hck_enc_len : (BitCodec.encode (some ck)).length = 289 := by
      rw [encode_opt_some, encode_chainKey_eq, List.length_append, List.length_append, List.length_singleton, encode_bv_length, encode_bv_length]
    have hsl_ck_idx : SliceAt w K.m0 K.a_g K.hp0 (S + 514) (BitCodec.encode ck.index) := by
      have h1 := hsl_rc_body.left; rw [hck, encode_opt_some, encode_chainKey_eq] at h1
      have h2 := h1.right; simp only [List.length_singleton] at h2; simpa [encode_bv_length, Nat.add_assoc] using h2.right
    have hf546 : Fits w (S + 546) := fits_mono hsl_rc_body.right.1 (by rw [hck, hck_enc_len]; omega)
    have hu32_ck := u32FldLen_le_6 ck.index.isLt
    set oC := oI + 1
    obtain ⟨hbC0, hbc1⟩ := blockAt_split (oC + 5) (a := const256 u5 ++ [.bin .add xS xS u5])
      (b := (rdKCode 4 8 ++ const32 u5 ++ [.bin .add xS xS u5, .copy xA u3] ++ u32FldLenCode (oC + 38)) ++
        (constByte u2 36#8 ++ [.bin .add u2 u2 u3] ++ ldScr 0 u1 ++ [.bin .add u1 u1 u2] ++ stScr 0 u1 ++ ldScr 1 xA))
      hbE (by simp only [ckSomeArm, List.append_assoc])
    obtain ⟨hbCR, hbCT⟩ := blkSplit (oB := oC + 54) hbc1 (by simp)
    let Mid514 : RAMCfg numRegs → Prop := fun c1 =>
      SSt w K (S + 514) tot (p_rc + 3) (rcCnt + 1) c1 ∧ c1.data.mem (K.hp0 + 0) = 35 ∧ c1.data.mem (K.hp0 + 7) = p_rc ∧
      (∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c1.data.mem x = m_pre_mk x)
    let MidC2 : RAMCfg numRegs → Prop := fun c2 =>
      ∃ c1, Mid514 c1 ∧ c2.queries = K.q0 ∧ c2.data.mem = c1.data.mem ∧ c2.data.regs u3 = u32FldLen ck.index.toNat ∧
        c2.data.regs xS = S + 546 ∧ ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → i ≠ xS → c2.data.regs i = c1.data.regs i
    have h0 : ∃ g, DetB (spec := spec) w M p oC 5 MidCk g (fun _ c1 => Mid514 c1) 5 :=
      aStr hbC0 (fun _ ⟨hS, _⟩ => by det_simp [const256, hS.2.2.2.2.2.2.1]; and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hf546 (by omega))
        (fun _ ⟨hS, hm0', hm7', _, _, hab'⟩ => ⟨scanSt_avoid_noStore hS (by rfl) (by rfl) (by det_simp [const256, hS.2.2.2.2.2.2.1]), hm0', hm7', hab'⟩)
    have hR := liftQEx (scan_rd32_u32Len_det (spec := spec) (M := M) (oC + 5) hbCR K.a_g (S + 514) K.hp0 K.q0 K.m0
        ck.index hw (fits_mono hfh1 (by omega)) (by simpa [Nat.add_assoc] using hf546) hsl_ck_idx)
      (Pre' := Mid514) (Post := MidC2)
      (fun _ ⟨hS, _⟩ => ⟨hS.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩)
      (fun c1 _ hM1 ⟨hq2, hm2, hu3, hxS, hK2⟩ => ⟨c1, hM1, hq2, hm2, hu3, hxS, hK2⟩)
    have hCT : ∃ g, DetB (spec := spec) w M p (oC + 54) 16 MidC2 g (fun _ c5 => PostCk c5) 16 :=
      aStr hbCT (fun c2 ⟨c1, ⟨hS1, hm0', _, _⟩, _, hm2, hu3, _, hK2⟩ => by
          have hHp := (hK2 regHp (by decide) (by decide) (by decide)).trans hS1.2.2.1
          have hm0_35 : c2.data.mem K.hp0 = 35 := by simpa using (congrFun hm2 (K.hp0 + 0)).trans hm0'
          det_simp [constByte, constByte_val, ldScr, stScr,
            show (36#8 : BitVec 8).toNat = 36 from rfl, show (36 / 16) <<< 4 + 36 % 16 = 36 from rfl, hHp, hu3, hm0_35, Nat.add_zero]
          and_intros <;> first | exact fits_64 hw (by decide) | exact fits_64 hw (by omega) | exact fits_mono hfh1 (by omega))
        (fun c2 ⟨c1, ⟨hS1, hm0', hm7', hab'⟩, hq2, hm2, hu3, hxS, hK2⟩ => by
          have hHp := (hK2 regHp (by decide) (by decide) (by decide)).trans hS1.2.2.1
          have hm0_35 : c2.data.mem K.hp0 = 35 := by simpa using (congrFun hm2 (K.hp0 + 0)).trans hm0'
          have hm1 : c2.data.mem (K.hp0 + 1) = K.a_g := (congrFun hm2 _).trans hS1.2.2.2.2.2.2.2.2.1
          have hSmks : S_mks = S + 546 := by dsimp only [S_mks]; rw [hck, hck_enc_len]
          let cCT := constByte u2 36#8 ++ [.bin .add u2 u2 u3] ++ ldScr 0 u1 ++ [.bin .add u1 u1 u2] ++ stScr 0 u1 ++ ldScr 1 xA
          have hmem : (execs cCT c2).data.mem = Function.update c1.data.mem K.hp0 (35 + (36 + u32FldLen ck.index.toNat)) := by
            det_simp [cCT, constByte, constByte_val, ldScr, stScr,
              show (36#8 : BitVec 8).toNat = 36 from rfl, show (36 / 16) <<< 4 + 36 % 16 = 36 from rfl, hHp, hu3, hm0_35, hm2, Nat.add_zero]
          have hav := execs_avoidRegs [regFp, regHp, xW, xMask, xS] cCT c2 (by rfl)
          exact ⟨scanSt_upd hS1 ((execs_queries cCT c2).trans hq2)
              ((hav regFp (by decide)).trans ((hK2 regFp (by decide) (by decide) (by decide)).trans hS1.2.1))
              ((hav regHp (by decide)).trans hHp)
              ((hav xW (by decide)).trans ((hK2 xW (by decide) (by decide) (by decide)).trans hS1.2.2.2.1))
              ((hav xMask (by decide)).trans ((hK2 xMask (by decide) (by decide) (by decide)).trans hS1.2.2.2.2.1))
              (by det_simp [cCT, constByte, ldScr, stScr, hHp, Nat.add_zero, show K.hp0 + 1 ≠ K.hp0 by omega, hm1])
              ((hav xS (by decide)).trans (hxS.trans hSmks.symm))
              (fun _ _ h0 _ _ _ _ _ => by rw [hmem, Function.update_of_ne h0])
              (by rw [hmem, Function.update_of_ne (by omega)]; exact hS1.2.2.2.2.2.2.2.2.2.2.1)
              (by rw [hmem, Function.update_of_ne (by omega)]; exact hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
              (by rw [hmem, Function.update_of_ne (by omega)]; exact hS1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2),
            by rw [hmem]; simp [ckWireLen, hck],
            by rw [hmem, Function.update_of_ne (by omega)]; exact hm7',
            fun x h1 h2 h3 h4 => by rw [hmem, Function.update_of_ne (by omega)]; exact hab' x h1 h2 h3 h4⟩)
    exact detMonoEx (iteFalse (Pre := MidCk) hbCkI (fun _ _ h => ⟨scanSt_goto _ h.1, h.2⟩) (detSeqEx (detSeqEx h0 hR) hCT)
        (fun _ _ hc => by simp [condHolds, hc.2.2.2.1, hc.2.2.2.2.1, hck])
        (fun _ _ hc => ⟨scanSt_goto _ hc.1, hc.2⟩) rfl rfl (by simp))
      (fun _ h => by dsimp only [MidCk]; rwa [hck]) (fun _ _ _ h => by dsimp only [PostCk] at h; rwa [hck] at h) (by omega)

set_option linter.unusedSimpArgs false in
private theorem rcTail_det (oT : Nat) (hbTail : BlockAt p oT (rcTailCode oT))
    (K : ScanCtx) (hp1 : Nat) (m_pre_mk : Nat → Nat) (S_mks S_next p_rc tot rcCnt v0 v2 : Nat)
    (nextNonEmpty : Bool) (rc : ReceiverChain)
    (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hp_rc : K.hp0 + 16 ≤ p_rc)
    (hp_next_le : p_rc + 3 + 2 * rc.messageKeys.length ≤ hp1)
    (hS_next_eq : S_mks + (BitCodec.encode rc.messageKeys).length = S_next)
    (hrcFld_fit : Fits w (tot + (lenFld 0x3a#8 (rcWireBody rc)).length))
    (hsl_rc_next_tag : SliceAt w K.m0 K.a_g K.hp0 S_next [nextNonEmpty]) :
    let p_next := p_rc + 3 + 2 * rc.messageKeys.length
    let m_ab_mk := Function.update (Function.update m_pre_mk p_rc v0) (p_rc + 2) v2
    let m_post_rc := Function.update (Function.update (writeMkTbl m_pre_mk (p_rc + 3) rc.messageKeys) p_rc (rcWireBody rc).length) (p_rc + 2) p_next
    ∃ gT, DetB (spec := spec) w M p oT 57
      (fun c5 => SSt w K (S_mks + (BitCodec.encode rc.messageKeys).length - 1) tot p_next (rcCnt + 1) c5 ∧
        c5.data.mem (K.hp0 + 0) = (rcWireBody rc).length ∧ c5.data.mem (K.hp0 + 7) = p_rc ∧
        MkTableAt c5.data.mem (p_rc + 3) rc.messageKeys ∧ (∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → c5.data.mem x = m_ab_mk x)) gT
      (fun _ c6 => SSt w K S_next (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) p_next (rcCnt + 1) c6 ∧
        c6.data.regs u3 = nextNonEmpty.toNat ∧ c6.data.regs u4 = 0 ∧
        (∀ x, K.hp0 + 16 ≤ x → x < p_next → c6.data.mem x = m_post_rc x)) 170 := by
  have hfp_fit : Fits w K.hp0 := fits_mono hfh1 (by omega)
  set p_next := p_rc + 3 + 2 * rc.messageKeys.length
  set m_ab_mk := Function.update (Function.update m_pre_mk p_rc v0) (p_rc + 2) v2
  set m_post_rc := Function.update (Function.update (writeMkTbl m_pre_mk (p_rc + 3) rc.messageKeys) p_rc (rcWireBody rc).length) (p_rc + 2) p_next
  obtain ⟨hbTa, hbt1⟩ := blockAt_split (oT + 16)
    (a := [.const u5 1, .bin .add xS xS u5] ++ ldScr 0 xF ++ ldScr 7 u1 ++ ldScr 6 u2 ++
      [.store u1 xF, .const u4 2, .bin .add u1 u1 u4, .store u1 u2, .copy xA xF])
    (b := (maskMod64XACode ++ lebLenCode (oT + 25)) ++
      (([.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xF] ++ addTot u3 ++ ldScr 1 xA) ++ rdBitCode))
    hbTail (by simp only [rcTailCode, List.append_assoc])
  obtain ⟨hbMLeb, hbt2⟩ := blockAt_split (oT + 35) hbt1 rfl
  obtain ⟨hbTEnd, hbTPrb⟩ := blockAt_split (oT + 48) hbt2 rfl
  set rcLen := (rcWireBody rc).length
  have hmks_pos : 1 ≤ (BitCodec.encode rc.messageKeys).length := by cases rc.messageKeys <;> simp [encode_list_nil, encode_list_cons]
  have hleb10 := lebLen_mod64 rcLen
  refine detParamWit (fun c => c.data.mem) fun _ ⟨cw, ⟨hSw, hm0w, hm7w, hmk_w, hab_w⟩, hm_eq⟩ => ?_
  subst hm_eq
  let mem_t := Function.update (Function.update cw.data.mem p_rc rcLen) (p_rc + 2) p_next
  have hmt_scr : ∀ k, k < 16 → mem_t (K.hp0 + k) = cw.data.mem (K.hp0 + k) := fun k _ => by
    simp only [mem_t, Function.update_apply, show K.hp0 + k ≠ p_rc + 2 by omega, show K.hp0 + k ≠ p_rc by omega, ↓reduceIte]
  have hm0_c : cw.data.mem K.hp0 = rcLen := by simpa using hm0w
  have hm1_t : mem_t (K.hp0 + 1) = K.a_g := (hmt_scr 1 (by decide)).trans hSw.2.2.2.2.2.2.2.2.1
  have hm3_t : mem_t (K.hp0 + 3) = tot := (hmt_scr 3 (by decide)).trans hSw.2.2.2.2.2.2.2.2.2.2.1
  have hTa : ∃ g, DetB (spec := spec) w M p oT 16
      (fun c => (SSt w K (S_mks + (BitCodec.encode rc.messageKeys).length - 1) tot p_next (rcCnt + 1) c ∧
        c.data.mem (K.hp0 + 0) = rcLen ∧ c.data.mem (K.hp0 + 7) = p_rc ∧
        MkTableAt c.data.mem (p_rc + 3) rc.messageKeys ∧ (∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → c.data.mem x = m_ab_mk x)) ∧ c.data.mem = cw.data.mem) g
      (fun _ c1 => BRegs w K mem_t S_next c1 ∧ c1.data.regs xF = rcLen ∧ c1.data.regs xA = rcLen) 16 :=
    aStr hbTa (fun _ ⟨⟨hS, _⟩, hmc⟩ => by
        det_simp [ldScr, hmc, hS.2.2.1, hS.2.2.2.2.2.2.1, hm0_c, hm7w, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Nat.add_zero, show K.hp0 + 6 ≠ p_rc by omega]
        and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hfh1 (by omega) | exact (by rw [show S_mks + (BitCodec.encode rc.messageKeys).length - 1 + 1 = S_next by rw [← hS_next_eq]; omega]; exact fits_mono hsl_rc_next_tag.1 (by omega)))
      (fun c ⟨⟨hS, _⟩, hmc⟩ => by
        let cTa := [.const u5 1, .bin .add xS xS u5] ++ ldScr 0 xF ++ ldScr 7 u1 ++ ldScr 6 u2 ++
          [.store u1 xF, .const u4 2, .bin .add u1 u1 u4, .store u1 u2, .copy xA xF]
        have hav := execs_avoidRegs [regFp, regHp, xW, xMask] cTa c (by rfl)
        exact ⟨⟨(execs_queries cTa c).trans hS.1,
          by det_simp [cTa, ldScr, hmc, hS.2.2.1, hm0_c, hm7w, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Nat.add_zero, show K.hp0 + 6 ≠ p_rc by omega]; rfl,
          (hav regFp (by decide)).trans hS.2.1, (hav regHp (by decide)).trans hS.2.2.1,
          (hav xW (by decide)).trans hS.2.2.2.1, (hav xMask (by decide)).trans hS.2.2.2.2.1,
          by det_simp [cTa, ldScr, hS.2.2.2.2.2.2.1]; rw [← hS_next_eq]; omega⟩,
         by det_simp [cTa, ldScr, hmc, hS.2.2.1, hm0_c, Nat.add_zero],
         by det_simp [cTa, ldScr, hmc, hS.2.2.1, hm0_c, Nat.add_zero]⟩)
  have hLb := bRegs_pureLen (K := K) (m := mem_t) (S := S_next) (vF := rcLen)
    (scan_maskLeb_det (spec := spec) (M := M) (oT + 16) hbMLeb rcLen K.q0 hw)
  have hTE0 : ∃ g, DetB (spec := spec) w M p (oT + 35) 13
      (fun c2 => BRegs w K mem_t S_next c2 ∧ c2.data.regs xF = rcLen ∧ c2.data.regs u3 = lebLen (rcLen % 2 ^ 64)) g
      (fun _ c2' => SSt w K S_next (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) p_next (rcCnt + 1) c2' ∧
        (∀ x, K.hp0 + 16 ≤ x → x < p_next → c2'.data.mem x = m_post_rc x)) 13 :=
    aStr hbTEnd (fun _ ⟨⟨_, hmt, _, hHp, _⟩, hxF, hu3⟩ => by
        det_simp [addTot, ldScr, stScr, hmt, hu3, hHp, hxF, hm3_t]
        and_intros <;> first | exact fits_64 hw (by decide) | exact fits_64 hw (by omega) | exact fits_mono hfh1 (by omega) | exact fits_mono hrcFld_fit (by rw [lenFld_length]; dsimp only [rcLen] at *; omega))
      (fun c2 ⟨hB, hxF, hu3⟩ => by
        let cTE := [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xF] ++ addTot u3 ++ ldScr 1 xA
        have hmem : (execs cTE c2).data.mem = Function.update mem_t (K.hp0 + 3) (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) := by
          det_simp [cTE, addTot, ldScr, stScr, hB.2.1, hu3, hB.2.2.2.1, hxF, hm3_t]; congr 1; rw [lenFld_length]; dsimp only [rcLen]; omega
        have hB' := bRegs_avoid hB (by rfl) hmem
        exact ⟨scanSt_upd hSw hB'.1 hB'.2.2.1 hB'.2.2.2.1 hB'.2.2.2.2.1 hB'.2.2.2.2.2.1
            (by det_simp [cTE, addTot, ldScr, stScr, hB.2.1, hB.2.2.2.1, show K.hp0 + 1 ≠ K.hp0 + 3 by omega, hm1_t]) hB'.2.2.2.2.2.2
            (fun z hz _ h3 _ _ _ _ => by rw [hmem, Function.update_of_ne h3]; simp only [mem_t, Function.update_apply, show z ≠ p_rc + 2 by omega, show z ≠ p_rc by omega, ↓reduceIte])
            (by rw [hmem]; simp)
            (by rw [hmem, Function.update_of_ne (by omega)]; exact (hmt_scr 6 (by decide)).trans hSw.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (by rw [hmem, Function.update_of_ne (by omega)]; exact (hmt_scr 15 (by decide)).trans hSw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2),
          fun x hx1 hx2 => by
            rw [hmem, Function.update_of_ne (by omega)]; simp only [mem_t, m_post_rc, Function.update_apply]
            by_cases hx_p2 : x = p_rc + 2
            · simp [hx_p2]
            · by_cases hx_p0 : x = p_rc
              · simp [hx_p2, hx_p0, rcLen]
              · simp only [hx_p2, hx_p0, ↓reduceIte]
                by_cases hx_lt3 : x < p_rc + 3
                · rw [writeMkTbl_lt _ (p_rc + 3) rc.messageKeys x hx_lt3]
                  simpa [m_ab_mk, Function.update_apply, hx_p2, hx_p0] using hab_w x hx1 hx_lt3
                · exact mkScan_mem_eq (p_rc + 3) rc.messageKeys cw.data.mem m_pre_mk hmk_w x (by omega) hx2⟩)
  have hTPrb := detLiftEx (scan_rdBit_det (spec := spec) (M := M) (oT + 48) hbTPrb K S_next
      (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) p_next (rcCnt + 1) nextNonEmpty hw hfp_fit
      (fits_mono hsl_rc_next_tag.1 (by omega)) hsl_rc_next_tag)
    (Pre' := fun c2' => SSt w K S_next (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) p_next (rcCnt + 1) c2' ∧
      (∀ x, K.hp0 + 16 ≤ x → x < p_next → c2'.data.mem x = m_post_rc x))
    (Post := fun c6 => SSt w K S_next (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) p_next (rcCnt + 1) c6 ∧
      c6.data.regs u3 = nextNonEmpty.toNat ∧ c6.data.regs u4 = 0 ∧ (∀ x, K.hp0 + 16 ≤ x → x < p_next → c6.data.mem x = m_post_rc x))
    (fun _ h => h.1) (fun _ _ ⟨_, hab'⟩ ⟨hS', hm', hu3, hu4, _⟩ => ⟨hS', hu3, hu4, fun x h1 h2 => (congrFun hm' x).trans (hab' x h1 h2)⟩)
  exact detSeqEx (detSeqEx (detSeqEx hTa hLb) hTE0) hTPrb (by omega) (by omega) (by omega)

set_option linter.unusedSimpArgs false in
private theorem rcScanLoop_det (oL : Nat) (hbL : BlockAt p oL (rcScanLoop oL))
    (K : ScanCtx) (hp1 : Nat) (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) :
    ∀ (rcs : List ReceiverChain) (S p_rc tot rcCnt : Nat) (tail : List Bool) (m_above : Nat → Nat),
      K.hp0 + 16 ≤ p_rc → p_rc + tblSize rcs ≤ hp1 → Fits w (rcCnt + rcs.length) →
      Fits w (tot + (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length) →
      SliceAt w K.m0 K.a_g K.hp0 S (BitCodec.encode rcs ++ tail) →
      ∃ gR, DetB (spec := spec) w M p oL 351
        (fun c => SSt w K S tot p_rc rcCnt c ∧ c.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0 ∧
          (∀ x, K.hp0 + 16 ≤ x → x < p_rc → c.data.mem x = m_above x)) gR
        (fun _ c' => SSt w K (S + (BitCodec.encode rcs).length - 1)
            (tot + (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length) (p_rc + tblSize rcs) (rcCnt + rcs.length) c' ∧
          RcTableAt c'.data.mem p_rc S rcs ∧ (∀ x, K.hp0 + 16 ≤ x → x < p_rc → c'.data.mem x = m_above x))
        (rcScanTime rcs)
  | [], S, p_rc, tot, rcCnt, _, m_above, _, _, _, _, _ => by
    obtain ⟨hbr, _, _⟩ := loop_parts 349 hbL
    exact detMonoEx (det_loop_done (spec := spec) (w := w) (M := M) (p := p) (.eq u3 u4)
      (fun c => SSt w K S tot p_rc rcCnt c ∧ c.data.regs u3 = 0 ∧ c.data.regs u4 = 0 ∧
        (∀ x, K.hp0 + 16 ≤ x → x < p_rc → c.data.mem x = m_above x))
      hbr (fun _ _ h => ⟨scanSt_goto _ h.1, h.2⟩) (fun _ _ hc => by simp [condHolds, hc.2.1, hc.2.2.1]))
      (fun _ h => h) (fun _ _ _ ⟨hS, _, _, hab⟩ => ⟨by simpa [encode_list_nil, tblSize] using hS, trivial, hab⟩) le_rfl
  | rc :: rcs, S, p_rc, tot, rcCnt, tail, m_above, hp_rc, hrc_hp1, hcnt_fit, htot_fit, hsl => by
    have hfp_fit : Fits w K.hp0 := fits_mono hfh1 (by omega)
    obtain ⟨hbr, hbB, hj⟩ := loop_parts 349 hbL
    set oR := oL + 1
    obtain ⟨hbHead, hbr1⟩ := blockAt_split (oR + 49) (a := rcHeadCode)
      (b := iteCode (.eq u3 u4) (ckSomeArm (oR + 50)) [] (oR + 49) ++ (rdBitCode ++ (mkScanLoop (oR + 130) ++ rcTailCode (oR + 292))))
      hbB (by simp only [rcScanBody, List.append_assoc])
    obtain ⟨hbCkI, hbr2⟩ := blockAt_split (oR + 121) hbr1 rfl
    obtain ⟨hbMkPrb, hbr3⟩ := blockAt_split (oR + 130) hbr2 rfl
    obtain ⟨hbMkL, hbTail⟩ := blockAt_split (oR + 292) hbr3 rfl
    have hsl_cons : SliceAt w K.m0 K.a_g K.hp0 (S + 1) (BitCodec.encode rc ++ (BitCodec.encode rcs ++ tail)) := by
      rw [encode_list_cons, List.append_assoc, List.append_assoc] at hsl; simpa using hsl.right
    have hsl_rc_body : SliceAt w K.m0 K.a_g K.hp0 (S + 257) (BitCodec.encode rc.chainKey ++ (BitCodec.encode rc.messageKeys ++ (BitCodec.encode rcs ++ tail))) := by
      rw [encode_receiverChain_eq, List.append_assoc, List.append_assoc] at hsl_cons; simpa [encode_pk_len, Nat.add_assoc] using hsl_cons.right
    have hsl_ck_tag : SliceAt w K.m0 K.a_g K.hp0 (S + 257) [rc.chainKey.isSome] := by
      cases hck : rc.chainKey with
      | none => rw [hck, encode_opt_none] at hsl_rc_body; simpa using hsl_rc_body.left
      | some _ => rw [hck, encode_opt_some] at hsl_rc_body; simpa using hsl_rc_body.left.left
    set S_mks := S + 257 + (BitCodec.encode rc.chainKey).length
    have hsl_mks : SliceAt w K.m0 K.a_g K.hp0 S_mks (BitCodec.encode rc.messageKeys ++ (BitCodec.encode rcs ++ tail)) := hsl_rc_body.right
    have hsl_mk0_tag : SliceAt w K.m0 K.a_g K.hp0 S_mks [!rc.messageKeys.isEmpty] := by
      cases hm : rc.messageKeys with
      | nil => rw [hm, encode_list_nil] at hsl_mks; simpa using hsl_mks.left
      | cons _ _ => rw [hm, encode_list_cons, List.append_assoc] at hsl_mks; simpa using hsl_mks.left
    set S_next := S + 1 + (BitCodec.encode rc).length
    have hS_next_eq : S_mks + (BitCodec.encode rc.messageKeys).length = S_next := by
      dsimp only [S_mks, S_next]; rw [encode_receiverChain_eq, List.length_append, List.length_append, encode_pk_len]; omega
    have hsl_rcs : SliceAt w K.m0 K.a_g K.hp0 S_next (BitCodec.encode rcs ++ tail) := by have := hsl_mks.right; rwa [hS_next_eq] at this
    have hsl_rc_next_tag : SliceAt w K.m0 K.a_g K.hp0 S_next [!rcs.isEmpty] := by
      cases hr : rcs with
      | nil => rw [hr, encode_list_nil] at hsl_rcs; simpa using hsl_rcs.left
      | cons _ _ => rw [hr, encode_list_cons, List.append_assoc] at hsl_rcs; simpa using hsl_rcs.left
    have hrcBody_eq : (rcWireBody rc).length = 35 + ckWireLen rc.chainKey + (rc.messageKeys.map fun mk => lenFld 0x22#8 (mkWireBody mk)).flatten.length := by
      unfold rcWireBody ckWireLen; have hsrk : rc.senderRatchetKey.bytes.toList.length = 32 := rc.senderRatchetKey.bytes.2
      cases rc.chainKey with
      | none => simp [hsrk]; omega
      | some ck => simp only [List.length_append, List.length_cons, List.length_nil, hsrk, u32Fld_length, keyToBytes32_length]; omega
    have hrcBody_fit : Fits w (rcWireBody rc).length := fits_mono htot_fit (by simp only [List.map_cons, List.flatten_cons, List.length_append, lenFld_length]; omega)
    have hrcFld_fit : Fits w (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) := fits_mono htot_fit (by simp only [List.map_cons, List.flatten_cons, List.length_append]; omega)
    set p_next := p_rc + 3 + 2 * rc.messageKeys.length
    have hp_next_le : p_next ≤ hp1 := by simp only [tblSize] at hrc_hp1; dsimp only [p_next]; omega
    have hcnt1_fit : Fits w (rcCnt + 1) := fits_mono hcnt_fit (by simp only [List.length_cons]; omega)
    let m_pre_mk : Nat → Nat := Function.update m_above (p_rc + 1) (S + 1)
    let m_post_rc : Nat → Nat := Function.update (Function.update (writeMkTbl m_pre_mk (p_rc + 3) rc.messageKeys) p_rc (rcWireBody rc).length) (p_rc + 2) p_next
    let PreR : RAMCfg numRegs → Prop := fun c => SSt w K S tot p_rc rcCnt c ∧ c.data.regs u3 = 1 ∧ c.data.regs u4 = 0 ∧ (∀ x, K.hp0 + 16 ≤ x → x < p_rc → c.data.mem x = m_above x)
    let MidR : RAMCfg numRegs → Prop := fun c => SSt w K S_next (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) p_next (rcCnt + 1) c ∧
      c.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧ c.data.regs u4 = 0 ∧ (∀ x, K.hp0 + 16 ≤ x → x < p_next → c.data.mem x = m_post_rc x)
    have hBody : ∃ gB, DetB (spec := spec) w M p oR 349 PreR gB (fun _ c1 => MidR c1) (398 + mkScanTime rc.messageKeys) := by
      have hH := rcHead_det (spec := spec) (M := M) oR hbHead K hp1 m_above S p_rc tot rcCnt rc.chainKey.isSome
        hw hfh1 hp_rc (by dsimp only [p_next] at hp_next_le; omega) hcnt1_fit hsl_ck_tag
      have hCk := rcCk_det (spec := spec) (M := M) (oR + 49) hbCkI K hp1 m_pre_mk S p_rc tot rcCnt
        rc.chainKey _ hw hfh1 hp_rc (by dsimp only [p_next] at hp_next_le; omega) hsl_rc_body
      have hb_mk_ite : (!rc.messageKeys.isEmpty).toNat = (if rc.messageKeys.isEmpty then 0 else 1) := by cases rc.messageKeys <;> rfl
      have hMkPrb := detLiftEx (scan_rdBit_det (spec := spec) (M := M) (oR + 121) hbMkPrb K S_mks tot (p_rc + 3) (rcCnt + 1)
          (!rc.messageKeys.isEmpty) hw hfp_fit (fits_mono hsl_mk0_tag.1 (by omega)) hsl_mk0_tag)
        (Pre' := fun c => SSt w K S_mks tot (p_rc + 3) (rcCnt + 1) c ∧ c.data.mem (K.hp0 + 0) = 35 + ckWireLen rc.chainKey ∧
          c.data.mem (K.hp0 + 7) = p_rc ∧ (∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c.data.mem x = m_pre_mk x))
        (Post := fun c4 => SSt w K S_mks tot (p_rc + 3) (rcCnt + 1) c4 ∧ c4.data.mem (K.hp0 + 0) = 35 + ckWireLen rc.chainKey ∧
          c4.data.mem (K.hp0 + 7) = p_rc ∧ c4.data.regs u3 = (if rc.messageKeys.isEmpty then 0 else 1) ∧ c4.data.regs u4 = 0 ∧
          (∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c4.data.mem x = m_pre_mk x))
        (fun _ h => h.1) (fun _ _ ⟨_, hm0', hm7', hab'⟩ ⟨hS', hm', hu3, hu4, _⟩ =>
          ⟨hS', (congrFun hm' _).trans hm0', (congrFun hm' _).trans hm7', hu3.trans hb_mk_ite, hu4, fun x h1 h2 h3 h4 => (congrFun hm' x).trans (hab' x h1 h2 h3 h4)⟩)
      have hb_rc_ite : (!rcs.isEmpty).toNat = (if rcs.isEmpty then 0 else 1) := by cases rcs <;> rfl
      have hMkAndTail : ∃ gMT, DetB (spec := spec) w M p (oR + 130) 219
          (fun c4 => SSt w K S_mks tot (p_rc + 3) (rcCnt + 1) c4 ∧ c4.data.mem (K.hp0 + 0) = 35 + ckWireLen rc.chainKey ∧
            c4.data.mem (K.hp0 + 7) = p_rc ∧ c4.data.regs u3 = (if rc.messageKeys.isEmpty then 0 else 1) ∧ c4.data.regs u4 = 0 ∧
            (∀ x, K.hp0 + 16 ≤ x → x < p_rc + 3 → x ≠ p_rc → x ≠ p_rc + 2 → c4.data.mem x = m_pre_mk x))
          gMT (fun _ c6 => MidR c6) (180 + mkScanTime rc.messageKeys) :=
        detParamWit (fun c => (c.data.mem p_rc, c.data.mem (p_rc + 2))) fun ⟨v0, v2⟩ _ =>
          let m_ab_mk := Function.update (Function.update m_pre_mk p_rc v0) (p_rc + 2) v2
          detSeqEx
            (detMonoEx (mkScanLoop_det (spec := spec) (M := M) (oR + 130) hbMkL K hp1 tot p_rc (rcCnt + 1) hw hfh1
                rc.messageKeys S_mks (p_rc + 3) (35 + ckWireLen rc.chainKey) (BitCodec.encode rcs ++ tail)
                m_ab_mk hp_rc le_rfl hp_next_le (by rwa [← hrcBody_eq]) hsl_mks)
              (fun _ ⟨⟨hS, hm0', hm7', hu3, hu4, hab⟩, hpair⟩ =>
                ⟨hS, hm0', hm7', hu3, hu4, fun x hx1 hx2 => by
                  obtain ⟨hv0, hv2⟩ := Prod.mk.inj hpair
                  simp only [m_ab_mk, Function.update_apply]; split_ifs <;> first | subst_vars; rfl | exact hab x hx1 hx2 (by omega) (by omega)⟩)
              (fun _ _ _ ⟨hS, hm0', hm7', hmk, hab⟩ => ⟨hS, hm0'.trans hrcBody_eq.symm, hm7', hmk, hab⟩) le_rfl)
            (detMonoEx (rcTail_det (spec := spec) (M := M) (oR + 292) hbTail K hp1 m_pre_mk S_mks S_next p_rc tot rcCnt v0 v2 (!rcs.isEmpty) rc
                hw hfh1 hp_rc hp_next_le hS_next_eq hrcFld_fit hsl_rc_next_tag)
              (fun _ h => h) (fun _ _ _ ⟨hS, hu3, hu4, hab⟩ => ⟨hS, hu3.trans hb_rc_ite, hu4, hab⟩) le_rfl)
            rfl rfl (by omega)
      exact detSeqEx (detSeqEx (detSeqEx hH hCk) hMkPrb) hMkAndTail (by omega) (by omega) (by omega)
    obtain ⟨gB, hgB⟩ := hBody
    obtain ⟨gRest, hgRest⟩ := rcScanLoop_det oL hbL K hp1 hw hfh1 rcs S_next p_next
      (tot + (lenFld 0x3a#8 (rcWireBody rc)).length) (rcCnt + 1) tail m_post_rc (by dsimp only [p_next]; omega)
      (by simp only [tblSize] at hrc_hp1; dsimp only [p_next]; omega)
      (by simp only [List.length_cons] at hcnt_fit; exact fits_mono hcnt_fit (by omega))
      (by simpa only [List.map_cons, List.flatten_cons, List.length_append, Nat.add_assoc] using htot_fit) hsl_rcs
    obtain ⟨gAll, hgAll⟩ := det_loop_step (spec := spec) (w := w) (M := M) (p := p) (.eq u3 u4) PreR MidR
      (fun c' => SSt w K (S_next + (BitCodec.encode rcs).length - 1)
          (tot + (lenFld 0x3a#8 (rcWireBody rc)).length + (rcs.map fun r => lenFld 0x3a#8 (rcWireBody r)).flatten.length)
          (p_next + tblSize rcs) (rcCnt + 1 + rcs.length) c' ∧
        RcTableAt c'.data.mem p_next S_next rcs ∧ (∀ x, K.hp0 + 16 ≤ x → x < p_next → c'.data.mem x = m_post_rc x))
      hbr hj (fun _ _ h => ⟨scanSt_goto _ h.1, h.2⟩) (fun _ _ h => ⟨scanSt_goto _ h.1, h.2⟩)
      (fun _ _ hc => by simp [condHolds, hc.2.1, hc.2.2.1]) hgB hgRest
    refine ⟨_, hgAll.mono' (fun _ hc => hc) (fun _ _ _ ⟨hS', hrc_rest, hab'⟩ => ?_) (by simp only [rcScanTime]; omega)⟩
    have hpos_rcs : 1 ≤ (BitCodec.encode rcs).length := by cases rcs <;> simp [encode_list_nil, encode_list_cons]
    have hS_end : S_next + (BitCodec.encode rcs).length - 1 = S + (BitCodec.encode (rc :: rcs)).length - 1 := by
      dsimp only [S_next]; rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton]; omega
    have hp_end : p_next + tblSize rcs = p_rc + tblSize (rc :: rcs) := by simp only [tblSize, p_next]; omega
    have hcnt_end : rcCnt + 1 + rcs.length = rcCnt + (rc :: rcs).length := by simp only [List.length_cons]; omega
    have htot_end : tot + (lenFld 0x3a#8 (rcWireBody rc)).length + (rcs.map fun r => lenFld 0x3a#8 (rcWireBody r)).flatten.length =
        tot + ((rc :: rcs).map fun r => lenFld 0x3a#8 (rcWireBody r)).flatten.length := by
      simp only [List.map_cons, List.flatten_cons, List.length_append, Nat.add_assoc]
    rw [hS_end, hp_end, hcnt_end, htot_end] at hS'
    refine ⟨hS', ⟨by simpa [m_post_rc, Function.update_apply, show p_rc ≠ p_rc + 2 by omega] using hab' p_rc hp_rc (by dsimp only [p_next]; omega),
      by rw [hab' (p_rc + 1) (by omega) (by dsimp only [p_next]; omega)]; simp only [m_post_rc, Function.update_apply, show p_rc + 1 ≠ p_rc + 2 by omega,
        show p_rc + 1 ≠ p_rc by omega, ↓reduceIte, writeMkTbl_lt _ (p_rc + 3) rc.messageKeys (p_rc + 1) (by omega), m_pre_mk, ite_true],
      by simpa [m_post_rc] using hab' (p_rc + 2) (by omega) (by dsimp only [p_next]; omega),
      (writeMkTbl_mkTableAt (p_rc + 3) rc.messageKeys m_pre_mk).ext (p_rc + 3) rc.messageKeys (fun x hx1 hx2 => by
        rw [hab' x (by omega) (by dsimp only [p_next]; omega)]; simp [m_post_rc, Function.update_apply, show x ≠ p_rc + 2 by omega, show x ≠ p_rc by omega]),
      hrc_rest⟩,
      fun x hx1 hx2 => by
        rw [hab' x hx1 (by dsimp only [p_next]; omega)]
        simp only [m_post_rc, Function.update_apply, show x ≠ p_rc + 2 by omega, show x ≠ p_rc by omega, ↓reduceIte,
          writeMkTbl_lt _ (p_rc + 3) rc.messageKeys x (by omega), m_pre_mk, show x ≠ p_rc + 1 by omega]⟩

set_option linter.unusedSimpArgs false in
private theorem segA3_det (o : Nat) (hb : BlockAt p o (segA3Code o))
    (K : ScanCtx) (hp1 S tot : Nat) (rcs : List ReceiverChain) (tail : List Bool)
    (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hhp1 : hp1 = K.hp0 + 16 + tblSize rcs)
    (htot_fit : Fits w (tot + (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length))
    (hsl : SliceAt w K.m0 K.a_g K.hp0 S (BitCodec.encode rcs ++ tail)) :
    ∃ g3, DetB (spec := spec) w M p o 362 (SSt w K S tot (K.hp0 + 16) 0) g3
      (fun _ c' => SSt w K (S + (BitCodec.encode rcs).length)
          (tot + (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length) hp1 rcs.length c' ∧
        RcTableAt c'.data.mem (K.hp0 + 16) S rcs) (rcScanTime rcs + 15) := by
  have hfp_fit : Fits w K.hp0 := fits_mono hfh1 (by omega)
  have hsl_tag : SliceAt w K.m0 K.a_g K.hp0 S [!rcs.isEmpty] := by
    cases hr : rcs with
    | nil => rw [hr, encode_list_nil] at hsl; simpa using hsl.left
    | cons _ _ => rw [hr, encode_list_cons, List.append_assoc] at hsl; simpa using hsl.left
  have hcnt_fit : Fits w (0 + rcs.length) := by
    have : rcs.length ≤ tblSize rcs := by clear * -; induction rcs with | nil => simp [tblSize] | cons _ _ ih => simp only [List.length_cons, tblSize]; omega
    exact fits_mono hfh1 (by omega)
  obtain ⟨hbRd, hb3_m⟩ := blockAt_split (o + 9) (a := rdBitCode) (b := rcScanLoop (o + 9) ++ [.const u5 1, .bin .add xS xS u5])
    hb (by simp only [segA3Code, List.append_assoc])
  obtain ⟨hbLoop, hbInc⟩ := blockAt_split (o + 360) hb3_m rfl
  have hb_ite : (!rcs.isEmpty).toNat = (if rcs.isEmpty then 0 else 1) := by cases rcs <;> rfl
  have h0 := detLiftEx (scan_rdBit_det (spec := spec) (M := M) o hbRd K S tot (K.hp0 + 16) 0
      (!rcs.isEmpty) hw hfp_fit (fits_mono hsl_tag.1 (by omega)) hsl_tag)
    (Post := fun c' => SSt w K S tot (K.hp0 + 16) 0 c' ∧ c'.data.regs u3 = (if rcs.isEmpty then 0 else 1) ∧
      c'.data.regs u4 = 0 ∧ ∀ x, K.hp0 + 16 ≤ x → x < K.hp0 + 16 → c'.data.mem x = K.m0 x)
    (fun _ h => h) (fun _ _ _ ⟨hS', _, hu3, hu4, _⟩ => ⟨hS', hu3.trans hb_ite, hu4, fun _ h1 h2 => by omega⟩)
  have hLoop := rcScanLoop_det (spec := spec) (M := M) (o + 9) hbLoop K hp1 hw hfh1 rcs S (K.hp0 + 16) tot 0 tail K.m0
    le_rfl (by omega) hcnt_fit htot_fit hsl
  have hpos : 1 ≤ (BitCodec.encode rcs).length := by cases rcs <;> simp [encode_list_nil, encode_list_cons]
  have hInc : ∃ g, DetB (spec := spec) w M p (o + 360) 2
      (fun c2 => SSt w K (S + (BitCodec.encode rcs).length - 1)
          (tot + (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length) (K.hp0 + 16 + tblSize rcs) (0 + rcs.length) c2 ∧
        RcTableAt c2.data.mem (K.hp0 + 16) S rcs ∧ (∀ x, K.hp0 + 16 ≤ x → x < K.hp0 + 16 → c2.data.mem x = K.m0 x)) g
      (fun _ c' => SSt w K (S + (BitCodec.encode rcs).length)
          (tot + (rcs.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length) hp1 rcs.length c' ∧
        RcTableAt c'.data.mem (K.hp0 + 16) S rcs) 2 :=
    aStr hbInc (fun _ ⟨hS, _, _⟩ => by det_simp [hS.2.2.2.2.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hsl.1 (by rw [List.length_append]; omega)⟩)
      (fun _ ⟨hS, hrc, _⟩ => by
        rw [← hhp1, Nat.zero_add] at hS
        exact ⟨scanSt_avoid_noStore hS (by rfl) (by rfl) (by det_simp [hS.2.2.2.2.2.2.1]; omega), hrc⟩)
  exact detSeqEx (detSeqEx h0 hLoop) hInc rfl rfl (by omega)

private theorem pendBob_det (oB : Nat) (hbBob : BlockAt p oB pendBobArm)
    (K : ScanCtx) (hp1 S1 tot rcCnt : Nat) (rcs : List ReceiverChain) (S_rcs : Nat)
    (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hhp1 : K.hp0 + 16 ≤ hp1) (htot_fit : Fits w (tot + 1640)) :
    ∃ g, DetB (spec := spec) w M p oB 16
      (fun c => SSt w K S1 tot hp1 rcCnt c ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs ∧ c.data.regs u2 = 1 ∧ c.data.regs u4 = 0) g
      (fun _ c' => SSt w K S1 (tot + 37) hp1 rcCnt c' ∧ c'.data.mem (K.hp0 + 8) = 1 ∧ RcTableAt c'.data.mem (K.hp0 + 16) S_rcs rcs) 16 :=
  aStr hbBob (fun _ ⟨hS, _⟩ => by
      det_simp [pendBobArm, stScr, constByte, constByte_val, addTot, ldScr,
        show (37#8 : BitVec 8).toNat = 37 from rfl, show (37 / 16) <<< 4 + 37 % 16 = 37 from rfl,
        hS.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.1, show K.hp0 + 3 ≠ K.hp0 + 8 by omega]
      and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hfh1 (by omega) | exact fits_mono htot_fit (by omega))
    (fun c ⟨hS, hrc, _, _⟩ => by
      have hmem : (execs pendBobArm c).data.mem = Function.update (Function.update c.data.mem (K.hp0 + 8) 1) (K.hp0 + 3) (tot + 37) := by
        det_simp [pendBobArm, stScr, constByte, constByte_val, addTot, ldScr,
          show (37#8 : BitVec 8).toNat = 37 from rfl, show (37 / 16) <<< 4 + 37 % 16 = 37 from rfl,
          hS.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.1, show K.hp0 + 3 ≠ K.hp0 + 8 by omega]
      exact ⟨scanSt_avoid_upd hS (by rfl) ((execs_avoidReg xS pendBobArm c (by rfl)).trans hS.2.2.2.2.2.2.1)
          (fun _ _ _ h3 _ _ h8 _ => by rw [hmem, Function.update_of_ne h3, Function.update_of_ne h8])
          (by rw [hmem, Function.update_self])
          (by rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (by rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2),
        by rw [hmem, Function.update_of_ne (by omega), Function.update_self],
        hrc.ext (K.hp0 + 16) S_rcs rcs (fun _ hx1 _ => by rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])⟩)

private def opkWireBytes : Option Nat → List (BitVec 8)
  | none => []
  | some u => 0x08#8 :: leb u

set_option linter.unusedSimpArgs false in
private theorem pendAliceOpk_det (oA : Nat)
    (hbA0 : BlockAt p oA ([.const u1 2] ++ stScr 8 u1 ++ ldScr 12 u2 ++ [.const u4 0]))
    (hbAOpk : BlockAt p (oA + 8)
      (iteCode (.eq u2 u4) (ldScr 13 xA ++ lebLenCode (oA + 12) ++ [.const u4 1, .bin .add xF u3 u4]) [.const xF 0] (oA + 8)))
    (K : ScanCtx) (hp1 S1 tot rcCnt : Nat) (rcs : List ReceiverChain) (S_rcs : Nat)
    (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hhp1 : K.hp0 + 16 ≤ hp1)
    (hopk : ∀ u, K.opkOpt = some u → u < 2 ^ 32) :
    ∃ g0O, DetB (spec := spec) w M p oA 26
      (fun c => SSt w K S1 tot hp1 rcCnt c ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs ∧ c.data.regs u2 = 0 ∧ c.data.regs u4 = 0) g0O
      (fun _ c2 => c2.queries = K.q0 ∧ c2.data.regs regFp = K.fp ∧ c2.data.regs regHp = K.hp0 ∧
        c2.data.regs xW = w ∧ c2.data.regs xMask = 2 ^ w - 1 ∧ c2.data.regs xS = S1 ∧
        c2.data.regs xF = (opkWireBytes K.opkOpt).length ∧ SMem K tot hp1 2 rcCnt rcs S_rcs c2) 88 := by
  set opkB := opkWireBytes K.opkOpt
  let MidOpk : RAMCfg numRegs → Prop := fun c =>
    SSt w K S1 tot hp1 rcCnt c ∧ c.data.mem (K.hp0 + 8) = 2 ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs ∧
    c.data.regs u2 = (if K.opkOpt.isSome then 1 else 0) ∧ c.data.regs u4 = 0
  let PostOpk : RAMCfg numRegs → Prop := fun c =>
    c.queries = K.q0 ∧ c.data.regs regFp = K.fp ∧ c.data.regs regHp = K.hp0 ∧
    c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xS = S1 ∧
    c.data.regs xF = opkB.length ∧ SMem K tot hp1 2 rcCnt rcs S_rcs c
  have hA0 : ∃ g, DetB (spec := spec) w M p oA 8
      (fun c => SSt w K S1 tot hp1 rcCnt c ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs ∧ c.data.regs u2 = 0 ∧ c.data.regs u4 = 0) g
      (fun _ c1 => MidOpk c1) 8 :=
    aStr hbA0 (fun _ ⟨hS, _⟩ => by det_simp [stScr, ldScr, hS.2.2.1]; and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hfh1 (by omega))
      (fun c ⟨hS, hrc, _, _⟩ => by
        obtain ⟨hS', hm8', hrc'⟩ := scanSt_avoid_upd8 (code := [.const u1 2] ++ stScr 8 u1 ++ ldScr 12 u2 ++ [.const u4 0]) (v8 := 2) hS hrc (by rfl) (by det_simp [stScr, ldScr, hS.2.2.1])
        exact ⟨hS', hm8', hrc', by det_simp [stScr, ldScr, hS.2.2.1, show K.hp0 + 12 ≠ K.hp0 + 8 by omega,
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1], rfl⟩)
  let armEO : List (RAMInstr numRegs) := ldScr 13 xA ++ lebLenCode (oA + 12) ++ [.const u4 1, .bin .add xF u3 u4]
  let armTO : List (RAMInstr numRegs) := [RAMInstr.const xF 0]
  obtain ⟨hbEO, hbTO⟩ := ite_arms ((oA + 8) + 1) ((oA + 8) + 15 + 2) hbAOpk rfl (by simp [armEO])
  have hAOpk : ∃ gO, DetB (spec := spec) w M p (oA + 8) 18 MidOpk gO (fun _ c2 => PostOpk c2) 80 := by
    cases hOpt : K.opkOpt with
    | none =>
      have hTO : ∃ g, DetB (spec := spec) w M p ((oA + 8) + 15 + 2) 1 MidOpk g (fun _ c2 => PostOpk c2) 1 :=
        aStr hbTO (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
          (fun _ ⟨hS, hm8, hrc, _, _⟩ => ⟨hS.1, by det_simp [armTO, hS.2.1], by det_simp [armTO, hS.2.2.1],
            by det_simp [armTO, hS.2.2.2.1], by det_simp [armTO, hS.2.2.2.2.1], by det_simp [armTO, hS.2.2.2.2.2.2.1],
            by dsimp only [opkB]; det_simp [armTO, opkWireBytes, hOpt], smem_of_sSt hS hm8 hrc rfl⟩) (by simp [armTO])
      exact detMonoEx (iteTrue (Pre := MidOpk) hbAOpk hTO (fun _ _ hc => by simp [condHolds, hc.2.2.2.1, hc.2.2.2.2, hOpt])
        (fun _ _ hc => ⟨scanSt_goto _ hc.1, hc.2⟩) (by simp [armEO]) (by simp [armTO]) (by simp [armEO, armTO]))
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    | some u =>
      have hu_lt := hopk u hOpt; have hleb5 := lebLen_u32 hu_lt
      obtain ⟨hbEO_0, hbEO_m⟩ := blockAt_split (oA + 12) (a := ldScr 13 xA)
        (b := lebLenCode (oA + 12) ++ [.const u4 1, .bin .add xF u3 u4]) hbEO (by simp only [armEO, List.append_assoc])
      obtain ⟨hbEO_1, hbEO_2⟩ := blockAt_split (oA + 22) hbEO_m rfl
      have hEO_all : ∃ gEO, DetB (spec := spec) w M p ((oA + 8) + 1) 15 MidOpk gEO (fun _ c2 => PostOpk c2) 75 :=
        detParamWit (fun c => c.data.mem) fun _ ⟨cw, ⟨hSw, hm8w, hrcw, _, _⟩, hm_eq⟩ => by
          subst hm_eq
          have hm13 : cw.data.mem (K.hp0 + 13) = u := by simpa [hOpt] using hSw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hLd : ∃ g, DetB (spec := spec) w M p (oA + 9) 3 (fun c => MidOpk c ∧ c.data.mem = cw.data.mem) g
              (fun _ c1 => BRegs w K cw.data.mem S1 c1 ∧ c1.data.regs xA = u) 3 :=
            aStr hbEO_0 (fun _ ⟨⟨hS, _⟩, _⟩ => by det_simp [ldScr, hS.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hfh1 (by omega)⟩)
              (fun c ⟨⟨hS, _⟩, hmc⟩ =>
                have hB : BRegs w K cw.data.mem S1 c := ⟨hS.1, hmc, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.2.1⟩
                ⟨bRegs_avoid hB (by rfl) ((execs_noStore _ c (by rfl)).trans hmc), by det_simp [ldScr, hmc, hS.2.2.1, hm13]⟩)
          have hLeb := liftQEx (scan_leb_det (spec := spec) (M := M) (oA + 12) hbEO_1 u K.q0 hw (by omega))
            (Pre' := fun c1 => BRegs w K cw.data.mem S1 c1 ∧ c1.data.regs xA = u)
            (Post := fun c2 => BRegs w K cw.data.mem S1 c2 ∧ c2.data.regs u3 = lebLen u)
            (fun _ ⟨⟨hq, _⟩, hxA⟩ => ⟨hq, hxA⟩)
            (fun _ _ ⟨⟨_, hmc, hFp, hHp, hW, hM, hxS⟩, _⟩ ⟨hq, hm, hu3, hK⟩ =>
              ⟨⟨hq, hm.trans hmc, (hK regFp (by decide) (by decide)).trans hFp, (hK regHp (by decide) (by decide)).trans hHp,
                (hK xW (by decide) (by decide)).trans hW, (hK xMask (by decide) (by decide)).trans hM,
                (hK xS (by decide) (by decide)).trans hxS⟩, hu3⟩)
          have hAdd : ∃ g, DetB (spec := spec) w M p (oA + 22) 2
              (fun c2 => BRegs w K cw.data.mem S1 c2 ∧ c2.data.regs u3 = lebLen u) g (fun _ c3 => PostOpk c3) 2 :=
            aStr hbEO_2 (fun _ ⟨_, hu3⟩ => by det_simp [hu3]; exact ⟨fits_64 hw (by decide), fits_64 hw (by omega)⟩)
              (fun c2 ⟨hB, hu3⟩ =>
                have hB' := bRegs_avoid hB (by rfl) ((execs_noStore [.const u4 1, .bin .add xF u3 u4] c2 (by rfl)).trans hB.2.1)
                ⟨hB'.1, hB'.2.2.1, hB'.2.2.2.1, hB'.2.2.2.2.1, hB'.2.2.2.2.2.1, hB'.2.2.2.2.2.2,
                 by det_simp [hu3]; simp only [opkB, opkWireBytes, hOpt, List.length_cons, lebLen], smem_of_sSt hSw hm8w hrcw hB'.2.1⟩)
          exact detSeqEx (detSeqEx hLd hLeb) hAdd (by omega) (by omega) (by omega)
      exact detMonoEx (iteFalse (Pre := MidOpk) hbAOpk (fun _ _ h => h) hEO_all
        (fun _ _ hc => by simp [condHolds, hc.2.2.2.1, hc.2.2.2.2, hOpt])
        (fun _ _ hc => ⟨scanSt_goto _ hc.1, hc.2⟩) (by simp [armEO]) (by simp [armTO]) (by simp [armEO, armTO]))
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact detSeqEx hA0 hAOpk rfl rfl le_rfl

set_option linter.unusedSimpArgs false in
private theorem pendAlice_det (oA : Nat) (hbAlice : BlockAt p oA (pendAliceArm oA))
    (K : ScanCtx) (hp1 S1 tot rcCnt : Nat) (rcs : List ReceiverChain) (S_rcs : Nat)
    (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hhp1 : K.hp0 + 16 ≤ hp1)
    (hspk : K.spkU < 2 ^ 32) (hpqspk : K.pqspkU < 2 ^ 32)
    (hopk : ∀ u, K.opkOpt = some u → u < 2 ^ 32) (htot_fit : Fits w (tot + 1640)) :
    let aliceAdd := 1612 + ((opkWireBytes K.opkOpt).length + i32FldLen K.spkU) + u32FldLen K.pqspkU
    ∃ gA, DetB (spec := spec) w M p oA 97
      (fun c => SSt w K S1 tot hp1 rcCnt c ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs ∧ c.data.regs u2 = 0 ∧ c.data.regs u4 = 0) gA
      (fun _ c' => SSt w K S1 (tot + aliceAdd) hp1 rcCnt c' ∧ c'.data.mem (K.hp0 + 8) = 2 ∧ RcTableAt c'.data.mem (K.hp0 + 16) S_rcs rcs) 310 := by
  set opkB := opkWireBytes K.opkOpt
  set aliceAdd := 1612 + (opkB.length + i32FldLen K.spkU) + u32FldLen K.pqspkU
  obtain ⟨hbA0, hba1⟩ := blockAt_split (oA + 8)
    (a := [.const u1 2] ++ stScr 8 u1 ++ ldScr 12 u2 ++ [.const u4 0])
    (b := iteCode (.eq u2 u4) (ldScr 13 xA ++ lebLenCode (oA + 12) ++ [.const u4 1, .bin .add xF u3 u4]) [.const xF 0] (oA + 8) ++
      (ldScr 11 xA ++ (i32FldLenCode (oA + 29) ++ (([.bin .add xF xF u3] ++ ldScr 14 xA) ++
        (u32FldLenCode (oA + 60) ++ (constByte u2 100#8 ++
          [.const u5 4, .bin .shiftLeft u2 u2 u5, .const u5 12, .bin .add u2 u2 u5,
           .bin .add u2 u2 xF, .bin .add u2 u2 u3] ++ addTot u2 ++ ldScr 1 xA))))))
    hbAlice (by simp only [pendAliceArm, List.append_assoc])
  obtain ⟨hbAOpk, hba2⟩ := blockAt_split (oA + 26) hba1 rfl
  obtain ⟨hbALd11, hba3⟩ := blockAt_split (oA + 29) hba2 rfl
  obtain ⟨hbAI32, hba4⟩ := blockAt_split (oA + 56) hba3 rfl
  obtain ⟨hbAAddF, hba5⟩ := blockAt_split (oA + 60) hba4 rfl
  obtain ⟨hbAU32, hbAEnd⟩ := blockAt_split (oA + 76) hba5 rfl
  have h0O := pendAliceOpk_det (spec := spec) (M := M) oA hbA0 hbAOpk K hp1 S1 tot rcCnt rcs S_rcs hw hfh1 hhp1 hopk
  have hopkB_le : opkB.length ≤ 6 := by
    dsimp only [opkB]
    cases ho : K.opkOpt with
    | none => simp [opkWireBytes]
    | some u => simp only [opkWireBytes, List.length_cons]; have := lebLen_u32 (hopk u ho); unfold lebLen at this; omega
  have hspk_le := i32FldLen_le_11 hspk; have hpq_le := u32FldLen_le_6 hpqspk
  have hARest : ∃ gAR, DetB (spec := spec) w M p (oA + 26) 71
      (fun c => c.queries = K.q0 ∧ c.data.regs regFp = K.fp ∧ c.data.regs regHp = K.hp0 ∧
        c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xS = S1 ∧
        c.data.regs xF = opkB.length ∧ SMem K tot hp1 2 rcCnt rcs S_rcs c) gAR
      (fun _ c' => SSt w K S1 (tot + aliceAdd) hp1 rcCnt c' ∧ c'.data.mem (K.hp0 + 8) = 2 ∧ RcTableAt c'.data.mem (K.hp0 + 16) S_rcs rcs) 210 :=
    detParamWit (fun c => c.data.mem) fun _ ⟨cw, hPw, hm_eq⟩ => by
      subst hm_eq
      have hMemW := hPw.2.2.2.2.2.2.2
      have hm1 := hMemW.2.1; have hm3 := hMemW.2.2.2.1; have hm11 := hMemW.2.2.2.2.2.2.2.2.2.2.1; have hm14 := hMemW.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hLd11 : ∃ g, DetB (spec := spec) w M p (oA + 26) 3
          (fun c => (c.queries = K.q0 ∧ c.data.regs regFp = K.fp ∧ c.data.regs regHp = K.hp0 ∧
            c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xS = S1 ∧
            c.data.regs xF = opkB.length ∧ SMem K tot hp1 2 rcCnt rcs S_rcs c) ∧ c.data.mem = cw.data.mem) g
          (fun _ c1 => BRegs w K cw.data.mem S1 c1 ∧ c1.data.regs xF = opkB.length ∧ c1.data.regs xA = K.spkU) 3 :=
        aStr hbALd11 (fun _ ⟨hP, _⟩ => by det_simp [ldScr, hP.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hfh1 (by omega)⟩)
          (fun c ⟨hP, hmc⟩ =>
            have hB : BRegs w K cw.data.mem S1 c := ⟨hP.1, hmc, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1⟩
            ⟨bRegs_avoid hB (by rfl) ((execs_noStore _ c (by rfl)).trans hmc),
             (execs_avoidReg xF _ c (by rfl)).trans hP.2.2.2.2.2.2.1, by det_simp [ldScr, hmc, hP.2.2.1, hm11]⟩)
      have hI32 := bRegs_pureLen (K := K) (m := cw.data.mem) (S := S1) (vF := opkB.length)
        (scan_i32_det (spec := spec) (M := M) (oA + 29) hbAI32 K.spkU K.q0 hw hspk)
      have hAddLd14 : ∃ g, DetB (spec := spec) w M p (oA + 56) 4
          (fun c2 => BRegs w K cw.data.mem S1 c2 ∧ c2.data.regs xF = opkB.length ∧ c2.data.regs u3 = i32FldLen K.spkU) g
          (fun _ c3 => BRegs w K cw.data.mem S1 c3 ∧ c3.data.regs xF = opkB.length + i32FldLen K.spkU ∧ c3.data.regs xA = K.pqspkU) 4 :=
        aStr hbAAddF (fun _ ⟨⟨_, _, _, hHp, _⟩, hxF, hu3⟩ => by det_simp [ldScr, hHp, hxF, hu3]; exact ⟨fits_64 hw (by omega), fits_64 hw (by decide), fits_mono hfh1 (by omega)⟩)
          (fun c2 ⟨hB, hxF, hu3⟩ => ⟨bRegs_avoid hB (by rfl) ((execs_noStore _ c2 (by rfl)).trans hB.2.1),
            by det_simp [ldScr, hxF, hu3], by det_simp [ldScr, hB.2.1, hB.2.2.2.1, hm14]⟩)
      have hU32 := bRegs_pureLen (K := K) (m := cw.data.mem) (S := S1) (vF := opkB.length + i32FldLen K.spkU)
        (scan_u32_det (spec := spec) (M := M) (oA + 60) hbAU32 K.pqspkU K.q0 hw hpqspk)
      have hAEnd : ∃ g, DetB (spec := spec) w M p (oA + 76) 21
          (fun c4 => BRegs w K cw.data.mem S1 c4 ∧ c4.data.regs xF = opkB.length + i32FldLen K.spkU ∧ c4.data.regs u3 = u32FldLen K.pqspkU) g
          (fun _ c' => SSt w K S1 (tot + aliceAdd) hp1 rcCnt c' ∧ c'.data.mem (K.hp0 + 8) = 2 ∧ RcTableAt c'.data.mem (K.hp0 + 16) S_rcs rcs) 21 :=
        aStr hbAEnd (fun _ ⟨⟨_, hmc, _, hHp, _⟩, hxF, hu3⟩ => by
            det_simp [constByte, constByte_val, constByte_eval, addTot, ldScr, stScr,
              show (100#8 : BitVec 8).toNat = 100 from rfl, show (100 / 16) <<< 4 + 100 % 16 = 100 from rfl, hmc, hu3, hHp, hxF, hm3]
            and_intros <;> first | exact fits_64 hw (by decide) | exact fits_64 hw (by omega) | exact fits_mono hfh1 (by omega) | exact fits_mono htot_fit (by omega))
          (fun c4 ⟨hB, hxF, hu3⟩ => by
            let cAE := constByte u2 100#8 ++ [.const u5 4, .bin .shiftLeft u2 u2 u5, .const u5 12, .bin .add u2 u2 u5,
              .bin .add u2 u2 xF, .bin .add u2 u2 u3] ++ addTot u2 ++ ldScr 1 xA
            have hmem : (execs cAE c4).data.mem = Function.update cw.data.mem (K.hp0 + 3) (tot + aliceAdd) := by
              det_simp [cAE, constByte, constByte_val, constByte_eval, addTot, ldScr, stScr,
                show (100#8 : BitVec 8).toNat = 100 from rfl, show (100 / 16) <<< 4 + 100 % 16 = 100 from rfl, hB.2.1, hu3, hB.2.2.2.1, hxF, hm3]; congr 1
            have hB' := bRegs_avoid hB (by rfl) hmem
            exact sSt_of_smem hB'.1 hB'.2.2.1 hB'.2.2.2.1 hB'.2.2.2.2.1 hB'.2.2.2.2.2.1
              (by det_simp [cAE, constByte, addTot, ldScr, stScr, hB.2.1, hB.2.2.2.1, show K.hp0 + 1 ≠ K.hp0 + 3 by omega, hm1])
              hB'.2.2.2.2.2.2 (smem_upd3 hMemW hmem))
      exact detSeqEx (detSeqEx (detSeqEx (detSeqEx hLd11 hI32) hAddLd14) hU32) hAEnd (by omega) (by omega) (by omega)
  exact detSeqEx h0O hARest rfl rfl (by omega)

set_option linter.unusedSimpArgs false in
private theorem segA4_det (o : Nat) (hb : BlockAt p o (segA4Code o))
    (K : ScanCtx) (hp1 S tot rcCnt : Nat) (pend : Bool)
    (kem1568 ek32 : List (BitVec 8)) (rcs : List ReceiverChain) (S_rcs : Nat) (tail : List Bool)
    (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hhp1 : K.hp0 + 16 ≤ hp1)
    (hspk : K.spkU < 2 ^ 32) (hpqspk : K.pqspkU < 2 ^ 32)
    (hopk : ∀ u, K.opkOpt = some u → u < 2 ^ 32)
    (hek : ek32.length = 32) (hkem : kem1568.length = 1568)
    (htot_fit : Fits w (tot + 1640)) (hsl : SliceAt w K.m0 K.a_g K.hp0 S ([pend] ++ tail)) :
    let pendBytes :=
      (if pend then
         let opkB := if K.isB then [] else match K.opkOpt with | none => [] | some u => 0x08#8 :: leb u
         let spkB := if K.isB then [] else i32Fld 0x18#8 K.spkU
         [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ spkB
       else []).length +
      (if pend && !K.isB then
         lenFld 0x72#8 (u32Fld 0x08#8 K.pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568))
       else []).length
    let mode := if !pend then 0 else if K.isB then 1 else 2
    ∃ g4, DetB (spec := spec) w M p o 136
      (fun c => SSt w K S tot hp1 rcCnt c ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs) g4
      (fun _ c' => SSt w K (S + 1) (tot + pendBytes) hp1 rcCnt c' ∧ c'.data.mem (K.hp0 + 8) = mode ∧ RcTableAt c'.data.mem (K.hp0 + 16) S_rcs rcs) 350 := by
  have hfS1 : Fits w (S + 1) := fits_mono hsl.1 (by simp)
  obtain ⟨hbPre, hbI⟩ := blockAt_split (o + 11) (a := rdBitCode ++ [.const u5 1, .bin .add xS xS u5])
    (b := iteCode (.eq u3 u4) (pendTrueArm (o + 12)) ([RAMInstr.const u1 0] ++ stScr 8 u1) (o + 11))
    hb (by simp only [segA4Code, List.append_assoc])
  let Mid : RAMCfg numRegs → Prop := fun c =>
    SSt w K (S + 1) tot hp1 rcCnt c ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs ∧ c.data.regs u3 = pend.toNat ∧ c.data.regs u4 = 0
  have hPre := liftQEx (scan_rdBitInc_det (spec := spec) (M := M) o hbPre K S tot hp1 rcCnt pend hw (fits_mono hfh1 (by omega)) hfS1 hsl.left)
    (Pre' := fun c => SSt w K S tot hp1 rcCnt c ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs) (Post := Mid)
    (fun _ h => h.1) (fun _ _ ⟨_, hrc⟩ ⟨hS, hm, hu3, hu4⟩ => ⟨hS, hm.symm ▸ hrc, hu3, hu4⟩)
  obtain ⟨hbP, hbT⟩ := ite_arms ((o + 11) + 1) ((o + 11) + 119 + 2) hbI rfl
  cases pend with
  | false =>
    have hT : ∃ g, DetB (spec := spec) w M p ((o + 11) + 119 + 2) 4 Mid g
        (fun _ c' => SSt w K (S + 1) tot hp1 rcCnt c' ∧ c'.data.mem (K.hp0 + 8) = 0 ∧ RcTableAt c'.data.mem (K.hp0 + 16) S_rcs rcs) 4 :=
      aStr hbT (fun _ ⟨hS, _⟩ => by det_simp [stScr, hS.2.2.1]; exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_mono hfh1 (by omega)⟩)
        (fun _ ⟨hS, hrc, _, _⟩ => scanSt_avoid_upd8 hS hrc (by rfl) (by det_simp [stScr, hS.2.2.1]))
    have hI := iteTrue (L := 125) (Pre := Mid) hbI hT (fun _ _ hc => by simp [condHolds, hc.2.2.1, hc.2.2.2])
      (fun _ _ hc => ⟨scanSt_goto _ hc.1, hc.2⟩) (by simp only [pendTrueArm_length]) rfl
      (by simp only [pendTrueArm_length, stScr, List.length_append, List.length_cons, List.length_nil])
    exact detMonoEx (detSeqEx hPre hI rfl rfl (by omega)) (fun _ h => h) (fun _ _ _ h => by simpa using h) le_rfl
  | true =>
    obtain ⟨hbP0, hbPI⟩ := blockAt_split ((o + 12) + 4) (a := ldScr 2 u2 ++ [.const u4 0])
      (b := iteCode (.eq u2 u4) pendBobArm (pendAliceArm ((o + 12) + 22)) ((o + 12) + 4))
      hbP (by simp only [pendTrueArm, List.append_assoc])
    let MidP : RAMCfg numRegs → Prop := fun c =>
      SSt w K (S + 1) tot hp1 rcCnt c ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs ∧ c.data.regs u2 = K.isB.toNat ∧ c.data.regs u4 = 0
    have hP0 : ∃ g, DetB (spec := spec) w M p ((o + 11) + 1) 4 Mid g (fun _ c' => MidP c') 4 :=
      aStr hbP0 (fun _ ⟨hS, _⟩ => by det_simp [ldScr, hS.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hfh1 (by omega), fits_64 hw (by decide)⟩)
        (fun c ⟨hS, hrc, _, _⟩ => ⟨scanSt_avoid_noStore hS (by rfl) (by rfl) ((execs_avoidReg xS _ c (by rfl)).trans hS.2.2.2.2.2.2.1),
          hrc, by det_simp [ldScr, hS.2.2.1, hS.2.2.2.2.2.2.2.2.2.1], rfl⟩)
    obtain ⟨hbBob, hbAlice⟩ := ite_arms (((o + 12) + 4) + 1) (((o + 12) + 4) + 16 + 2) hbPI rfl
    cases hB : K.isB with
    | true =>
      have hPI := iteFalse (L := 115) (Pre := MidP) hbPI (fun _ _ h => ⟨scanSt_goto _ h.1, h.2⟩)
        (detMonoEx (Pre' := MidP) (pendBob_det (spec := spec) (M := M) (((o + 12) + 4) + 1) hbBob K hp1 (S + 1) tot rcCnt rcs S_rcs hw hfh1 hhp1 htot_fit)
          (fun _ ⟨hS, hrc, hu2, hu4⟩ => ⟨hS, hrc, by simpa [hB] using hu2, hu4⟩) (fun _ _ _ h => h) le_rfl)
        (fun _ _ hc => by simp [condHolds, hc.2.2.1, hc.2.2.2, hB]) (fun _ _ hc => ⟨scanSt_goto _ hc.1, hc.2⟩)
        rfl (by simp only [pendBobArm_length])
        (by simp only [pendBobArm_length, pendAliceArm_length])
      have hI := iteFalse (L := 125) (Pre := Mid) hbI (fun _ _ h => ⟨scanSt_goto _ h.1, h.2⟩) (detSeqEx hP0 hPI rfl rfl le_rfl)
        (fun _ _ hc => by simp [condHolds, hc.2.2.1, hc.2.2.2]) (fun _ _ hc => ⟨scanSt_goto _ hc.1, hc.2⟩)
        rfl (by simp only [pendTrueArm_length])
        (by simp only [pendTrueArm_length, stScr, List.length_append, List.length_cons, List.length_nil])
      exact detMonoEx (detSeqEx hPre hI rfl rfl (by omega)) (fun _ h => h) (fun _ _ _ ⟨hS', hm8, hrc⟩ => ⟨by simpa [hB, hek] using hS', by simpa [hB] using hm8, hrc⟩) le_rfl
    | false =>
      set opkB := opkWireBytes K.opkOpt
      set aliceAdd := 1612 + (opkB.length + i32FldLen K.spkU) + u32FldLen K.pqspkU
      have halice_eq :
          ([0x4a#8, BitVec.ofNat 8 (35 + opkB.length + (i32Fld 0x18#8 K.spkU).length)] ++
            opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ i32Fld 0x18#8 K.spkU).length +
          (lenFld 0x72#8 (u32Fld 0x08#8 K.pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568))).length = aliceAdd := by
        have h1 : (u32Fld 0x08#8 K.pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)).length = 1572 + u32FldLen K.pqspkU := by
          simp only [List.length_append, List.length_cons, List.length_nil, u32Fld_length, hkem]; omega
        rw [lenFld_length, h1, lebLen_1572_add (u32FldLen_le_6 hpqspk)]
        simp only [List.length_append, List.length_cons, List.length_nil, hek, i32Fld_length]; dsimp only [aliceAdd]; omega
      have hPI := iteTrue (L := 115) (Pre := MidP) hbPI
        (detMonoEx (Pre' := MidP) (pendAlice_det (spec := spec) (M := M) (((o + 12) + 4) + 16 + 2) hbAlice K hp1 (S + 1) tot rcCnt rcs S_rcs hw hfh1 hhp1 hspk hpqspk hopk htot_fit)
          (fun _ ⟨hS, hrc, hu2, hu4⟩ => ⟨hS, hrc, by simpa [hB] using hu2, hu4⟩) (fun _ _ _ h => h) le_rfl)
        (fun _ _ hc => by simp [condHolds, hc.2.2.1, hc.2.2.2, hB]) (fun _ _ hc => ⟨scanSt_goto _ hc.1, hc.2⟩)
        (by simp only [pendBobArm_length]) (by simp only [pendAliceArm_length])
        (by simp only [pendBobArm_length, pendAliceArm_length])
      have hI := iteFalse (L := 125) (Pre := Mid) hbI (fun _ _ h => ⟨scanSt_goto _ h.1, h.2⟩) (detSeqEx hP0 hPI rfl rfl le_rfl)
        (fun _ _ hc => by simp [condHolds, hc.2.2.1, hc.2.2.2]) (fun _ _ hc => ⟨scanSt_goto _ hc.1, hc.2⟩)
        rfl (by simp only [pendTrueArm_length])
        (by simp only [pendTrueArm_length, stScr, List.length_append, List.length_cons, List.length_nil])
      have hpB_eq :
          ((if true = true then
             let opkB0 := if false = true then [] else match K.opkOpt with | none => [] | some u => 0x08#8 :: leb u
             let spkB0 := if false = true then [] else i32Fld 0x18#8 K.spkU
             [0x4a#8, BitVec.ofNat 8 (35 + opkB0.length + spkB0.length)] ++ opkB0 ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ spkB0
           else []).length +
          (if (true && !false) = true then
             lenFld 0x72#8 (u32Fld 0x08#8 K.pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568))
           else []).length) = aliceAdd := by
        cases hO : K.opkOpt <;> simpa [opkB, opkWireBytes, hO] using halice_eq
      exact detMonoEx (detSeqEx hPre hI rfl rfl (by omega)) (fun _ h => h)
        (fun _ _ _ ⟨hS', hm8, hrc⟩ => ⟨by rw [hpB_eq]; exact hS', by simpa [hB] using hm8, hrc⟩) le_rfl

private theorem segA5_det (o : Nat) (hb : BlockAt p o (segA5Code o))
    (K : ScanCtx) (hp1 S tot rcCnt mode : Nat) (rcs : List ReceiverChain) (S_rcs : Nat)
    (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hhp1 : K.hp0 + 16 ≤ hp1)
    (hremR : K.remReg < 2 ^ 32) (hlocR : K.locReg < 2 ^ 32)
    (htot_fit : Fits w (tot + u32FldLen K.remReg + u32FldLen K.locReg + 35)) :
    ∃ g5, DetB (spec := spec) w M p o 61
      (fun c => SSt w K S tot hp1 rcCnt c ∧ c.data.mem (K.hp0 + 8) = mode ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs) g5
      (fun _ c' => SSt w K S (tot + u32FldLen K.remReg + u32FldLen K.locReg + 35) hp1 rcCnt c' ∧
        c'.data.mem (K.hp0 + 8) = mode ∧ RcTableAt c'.data.mem (K.hp0 + 16) S_rcs rcs) 180 := by
  obtain ⟨hb0, hbs1⟩ := blockAt_split (o + 3) (a := ldScr 9 xA)
    (b := u32FldLenCode (o + 3) ++ ((addTot u3 ++ ldScr 10 xA) ++
      (u32FldLenCode (o + 29) ++ (constByte u2 35#8 ++ [.bin .add u3 u3 u2] ++ addTot u3 ++ ldScr 1 xA))))
    hb (by simp only [segA5Code, List.append_assoc])
  obtain ⟨hbU1, hbs2⟩ := blkSplit (oB := o + 19) hbs1 (by simp)
  obtain ⟨hbM, hbs3⟩ := blkSplit (oB := o + 29) hbs2 (by simp)
  obtain ⟨hbU2, hbE⟩ := blkSplit (oB := o + 45) hbs3 (by simp)
  have hu32_r := u32FldLen_le_6 hremR; have hu32_l := u32FldLen_le_6 hlocR
  let Lift (t' : Nat) (c : RAMCfg numRegs) : Prop :=
    ∃ c0, SSt w K S t' hp1 rcCnt c0 ∧ c0.data.mem (K.hp0 + 8) = mode ∧ RcTableAt c0.data.mem (K.hp0 + 16) S_rcs rcs ∧
      c.queries = K.q0 ∧ c.data.mem = c0.data.mem ∧ ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c.data.regs i = c0.data.regs i
  have h0 : ∃ g, DetB (spec := spec) w M p o 3
      (fun c => SSt w K S tot hp1 rcCnt c ∧ c.data.mem (K.hp0 + 8) = mode ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs) g
      (fun _ c1 => Lift tot c1 ∧ c1.data.regs xA = K.remReg) 3 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb0).mono'
      (fun _ ⟨hS, _⟩ => by det_simp [ldScr, hS.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hfh1 (by omega)⟩)
      (fun c _ ⟨hS, hm8, hrc⟩ _ =>
        ⟨⟨c, hS, hm8, hrc, by simp [ldScr, hS.1], rfl, fun i hi hne => by have h15 : i ≠ u5 := (fun h => by subst h; simp at hi); det_simp [ldScr, hne, h15]⟩,
         by det_simp [ldScr, hS.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩) le_rfl⟩
  have hU1 := liftQEx (scan_u32_det (spec := spec) (M := M) (o + 3) hbU1 K.remReg K.q0 hw hremR)
    (Pre' := fun c1 => Lift tot c1 ∧ c1.data.regs xA = K.remReg) (Post := fun c2 => Lift tot c2 ∧ c2.data.regs u3 = u32FldLen K.remReg)
    (fun _ ⟨⟨_, _, _, _, hq, _, _⟩, hxA⟩ => ⟨hq, hxA⟩)
    (fun _ _ ⟨⟨c0, hS0, hm8, hrc, _, hm0, hK0⟩, _⟩ ⟨hq', hm', hu3, hK'⟩ =>
      ⟨⟨c0, hS0, hm8, hrc, hq', hm'.trans hm0, fun i hi hA => (hK' i hi hA).trans (hK0 i hi hA)⟩, hu3⟩)
  have hM : ∃ g, DetB (spec := spec) w M p (o + 19) 10
      (fun c2 => Lift tot c2 ∧ c2.data.regs u3 = u32FldLen K.remReg) g
      (fun _ c3 => Lift (tot + u32FldLen K.remReg) c3 ∧ c3.data.regs xA = K.locReg) 10 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 19) hbM).mono'
      (fun c2 ⟨⟨c0, hS0, _, _, _, hm0, hK0⟩, hu3⟩ => by
        have hHp := (hK0 regHp (by decide) (by decide)).trans hS0.2.2.1
        have hm3 : c2.data.mem (K.hp0 + 3) = tot := (congrFun hm0 _).trans hS0.2.2.2.2.2.2.2.2.2.2.1
        det_simp [addTot, ldScr, stScr, hHp, hu3, hm3]
        repeat' constructor
        all_goals first | exact fits_64 hw (by decide) | exact fits_mono hfh1 (by omega) | exact fits_mono htot_fit (by omega))
      (fun c2 _ ⟨⟨c0, hS0, hm8, hrc, hq0, hm0, hK0⟩, hu3⟩ _ => by
        have hHp := (hK0 regHp (by decide) (by decide)).trans hS0.2.2.1
        have hm3 : c2.data.mem (K.hp0 + 3) = tot := (congrFun hm0 _).trans hS0.2.2.2.2.2.2.2.2.2.2.1
        have hm10 : c2.data.mem (K.hp0 + 10) = K.locReg := (congrFun hm0 _).trans hS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        let c' := execs (addTot u3 ++ ldScr 10 xA) c2
        have hmem : c'.data.mem = Function.update c0.data.mem (K.hp0 + 3) (tot + u32FldLen K.remReg) := by
          det_simp [c', addTot, ldScr, stScr, hHp, hu3, hm3, hm0]
        let c1 : RAMCfg numRegs := { c0 with data := { c0.data with mem := c'.data.mem } }
        exact ⟨⟨c1, scanSt_of_upd3 hS0 hS0.1 hmem hS0.2.1 hS0.2.2.1 hS0.2.2.2.1 hS0.2.2.2.2.1 hS0.2.2.2.2.2.1 hS0.2.2.2.2.2.2.1,
          by show c'.data.mem (K.hp0 + 8) = mode; rw [hmem, Function.update_of_ne (by omega)]; exact hm8,
          hrc.ext (K.hp0 + 16) S_rcs rcs (fun x hx1 _ => by show c'.data.mem x = _; rw [hmem, Function.update_of_ne (by omega)]),
          by simp [addTot, ldScr, stScr, hq0], rfl, fun i hi hA => by
            have h11 : i ≠ u1 := (fun h => by subst h; simp at hi); have h15 : i ≠ u5 := (fun h => by subst h; simp at hi)
            show c'.data.regs i = c0.data.regs i; det_simp [c', addTot, ldScr, stScr, hA, h11, h15]; exact hK0 i hi hA⟩,
          by show c'.data.regs xA = K.locReg; det_simp [c', addTot, ldScr, stScr, hHp, hm10, show K.hp0 + 10 ≠ K.hp0 + 3 by omega]⟩) le_rfl⟩
  have hU2 := liftQEx (scan_u32_det (spec := spec) (M := M) (o + 29) hbU2 K.locReg K.q0 hw hlocR)
    (Pre' := fun c3 => Lift (tot + u32FldLen K.remReg) c3 ∧ c3.data.regs xA = K.locReg)
    (Post := fun c4 => Lift (tot + u32FldLen K.remReg) c4 ∧ c4.data.regs u3 = u32FldLen K.locReg)
    (fun _ ⟨⟨_, _, _, _, hq, _, _⟩, hxA⟩ => ⟨hq, hxA⟩)
    (fun _ _ ⟨⟨c0, hS0, hm8, hrc, _, hm0, hK0⟩, _⟩ ⟨hq', hm', hu3, hK'⟩ =>
      ⟨⟨c0, hS0, hm8, hrc, hq', hm'.trans hm0, fun i hi hA => (hK' i hi hA).trans (hK0 i hi hA)⟩, hu3⟩)
  have hE := detLiftEx (scan_addByteTot_det (spec := spec) (M := M) (o + 45) 35#8 hbE K S
      (tot + u32FldLen K.remReg) hp1 rcCnt (u32FldLen K.locReg) hw (fits_mono hfh1 (by omega)) (by omega) (by simpa [Nat.add_assoc] using htot_fit))
    (Pre' := fun c4 => Lift (tot + u32FldLen K.remReg) c4 ∧ c4.data.regs u3 = u32FldLen K.locReg)
    (Post := fun c' => SSt w K S (tot + u32FldLen K.remReg + u32FldLen K.locReg + 35) hp1 rcCnt c' ∧
      c'.data.mem (K.hp0 + 8) = mode ∧ RcTableAt c'.data.mem (K.hp0 + 16) S_rcs rcs)
    (fun _ ⟨⟨c0, hS0, _, _, hq, hm0, hK0⟩, hu3⟩ => ⟨⟨c0, hS0, hq, hm0, hK0⟩, hu3⟩)
    (fun _ _ ⟨⟨c0, _, hm8, hrc, _, hm0, _⟩, _⟩ ⟨hS', hm'⟩ =>
      ⟨by simpa [Nat.add_assoc] using hS', by rw [hm', Function.update_of_ne (by omega), hm0]; exact hm8,
       hrc.ext (K.hp0 + 16) S_rcs rcs (fun x hx1 _ => by rw [hm', Function.update_of_ne (by omega), hm0])⟩)
  exact detSeqEx (detSeqEx (detSeqEx (detSeqEx h0 hU1) hM) hU2) hE rfl rfl (by omega)

set_option linter.unusedSimpArgs false in
private theorem segA6_det (o : Nat) (hb : BlockAt p o (segA6Code o))
    (K : ScanCtx) (hp1 S tot rcCnt mode : Nat) (pq : List (BitVec 8))
    (rcs : List ReceiverChain) (S_rcs : Nat) (tail : List Bool)
    (hw : 64 ≤ w) (hfh1 : Fits w (hp1 + 20)) (hhp1 : K.hp0 + 16 ≤ hp1)
    (htot_fit : Fits w (tot + (bytesFld 0x7a#8 pq).length))
    (hsl : SliceAt w K.m0 K.a_g K.hp0 S ((fl pq ++ [false]) ++ tail)) :
    ∃ g6, DetB (spec := spec) w M p o 60
      (fun c => SSt w K S tot hp1 rcCnt c ∧ c.data.mem (K.hp0 + 8) = mode ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs) g6
      (fun _ c' => c'.queries = K.q0 ∧ c'.data.regs regFp = K.fp ∧ c'.data.regs regHp = K.hp0 ∧
        SMem K (tot + (bytesFld 0x7a#8 pq).length) hp1 mode rcCnt rcs S_rcs c') (15 * pq.length + 120) := by
  have hfp_fit : Fits w K.hp0 := fits_mono hfh1 (by omega)
  let armE : List (RAMInstr numRegs) := [.copy xA xE] ++ (maskMod64XACode ++ lebLenCode (o + 39)) ++ [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xE] ++ addTot u3
  obtain ⟨hbSc, hb6_m⟩ := blockAt_split (o + 27) (a := scan1BytesCode o) (b := [.const u1 0] ++ iteCode (.eq xE u1) armE [] (o + 28))
    hb (by simp only [segA6Code, armE, List.append_assoc])
  obtain ⟨hbZ, hbI⟩ := blockAt_split (o + 28) hb6_m rfl
  refine detParamWit (fun c => c.data.mem) fun _ ⟨cw, ⟨hSw, hm8w, hrcw⟩, hm_eq⟩ => ?_
  subst hm_eq
  have hMemW := smem_of_sSt hSw hm8w hrcw rfl
  have hm3 := hSw.2.2.2.2.2.2.2.2.2.2.1
  let Mid : RAMCfg numRegs → Prop := fun c =>
    c.queries = K.q0 ∧ c.data.mem = cw.data.mem ∧ c.data.regs xE = pq.length ∧ c.data.regs u1 = 0 ∧ c.data.regs regFp = K.fp ∧ c.data.regs regHp = K.hp0
  let Post6 : RAMCfg numRegs → Prop := fun c' =>
    c'.queries = K.q0 ∧ c'.data.regs regFp = K.fp ∧ c'.data.regs regHp = K.hp0 ∧
    SMem K (tot + (bytesFld 0x7a#8 pq).length) hp1 mode rcCnt rcs S_rcs c'
  have hSc := liftQEx (scan_scan1Bytes_det (spec := spec) (M := M) o hbSc K.a_g S K.hp0 K.q0 K.m0 pq hw hfp_fit hsl.left)
    (Pre' := fun c => (SSt w K S tot hp1 rcCnt c ∧ c.data.mem (K.hp0 + 8) = mode ∧ RcTableAt c.data.mem (K.hp0 + 16) S_rcs rcs) ∧ c.data.mem = cw.data.mem)
    (Post := fun c1 => c1.queries = K.q0 ∧ c1.data.mem = cw.data.mem ∧ c1.data.regs xE = pq.length ∧ c1.data.regs regFp = K.fp ∧ c1.data.regs regHp = K.hp0)
    (fun _ ⟨⟨hS, _⟩, _⟩ => ⟨hS.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩)
    (fun _ _ ⟨⟨hS, _⟩, hmc⟩ ⟨hq, hm, _, hxE, hK⟩ =>
      ⟨hq, hm.trans hmc, hxE, (hK regFp (by decide) (by decide) (by decide)).trans hS.2.1,
       (hK regHp (by decide) (by decide) (by decide)).trans hS.2.2.1⟩)
  have hZ : ∃ g, DetB (spec := spec) w M p (o + 27) 1
      (fun c1 => c1.queries = K.q0 ∧ c1.data.mem = cw.data.mem ∧ c1.data.regs xE = pq.length ∧ c1.data.regs regFp = K.fp ∧ c1.data.regs regHp = K.hp0) g
      (fun _ c2 => Mid c2) 1 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 27) hbZ).mono' (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
      (fun _ _ ⟨hq, hmc, hxE, hFp, hHp⟩ _ => ⟨hq, hmc, by det_simp [hxE], rfl, by det_simp [hFp], by det_simp [hHp]⟩) le_rfl⟩
  have hPre := detSeqEx hSc hZ rfl rfl le_rfl
  obtain ⟨hbE, hbT⟩ := ite_arms ((o + 28) + 1) ((o + 28) + 30 + 2) hbI rfl (by simp [armE])
  rcases pq with _ | ⟨b0, pq_rest⟩
  · have hT : ∃ g, DetB (spec := spec) w M p ((o + 28) + 30 + 2) 0 Mid g (fun _ c' => Post6 c') 0 :=
      ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [] _ hbT).mono' (fun _ _ => trivial)
        (fun _ _ ⟨hq, hmc, _, _, hFp, hHp⟩ _ => ⟨hq, hFp, hHp, by simpa [bytesFld] using smem_of_sSt hSw hm8w hrcw hmc⟩) le_rfl⟩
    exact detSeqEx hPre (iteTrue (L := 32) (Pre := Mid) hbI hT (fun _ _ hc => by simp [condHolds, hc.2.2.1, hc.2.2.2.1])
      (fun _ _ h => h) (by simp [armE]) rfl (by simp [armE])) rfl rfl (by omega)
  · set L := (b0 :: pq_rest).length
    have hL_ne : L ≠ 0 := by simp [L]
    have hleb10 := lebLen_mod64 L
    have hbf_len : (bytesFld 0x7a#8 (b0 :: pq_rest)).length = 1 + lebLen (L % 2 ^ 64) + L := by simp [bytesFld, lenFld_length, L]
    obtain ⟨hbCp, hbe0⟩ := blockAt_split (o + 30) (a := [.copy xA xE])
      (b := (maskMod64XACode ++ lebLenCode (o + 39)) ++ ([.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xE] ++ addTot u3))
      hbE (by simp only [armE, List.append_assoc])
    obtain ⟨hbMLeb, hbET⟩ := blockAt_split (o + 49) hbe0 rfl
    have hCp : ∃ g, DetB (spec := spec) w M p (o + 29) 1 Mid g
        (fun _ c1 => c1.queries = K.q0 ∧ c1.data.mem = cw.data.mem ∧ c1.data.regs xA = L ∧ c1.data.regs xE = L ∧ c1.data.regs regFp = K.fp ∧ c1.data.regs regHp = K.hp0) 1 :=
      ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hbCp).mono' (fun _ _ => ⟨trivial, trivial⟩)
        (fun _ _ ⟨hq, hmc, hxE, _, hFp, hHp⟩ _ => ⟨hq, hmc, by det_simp [L, hxE], by det_simp [L, hxE], by det_simp [hFp], by det_simp [hHp]⟩) le_rfl⟩
    have hML := liftQEx (scan_maskLeb_det (spec := spec) (M := M) (o + 30) hbMLeb L K.q0 hw)
      (Pre' := fun c1 => c1.queries = K.q0 ∧ c1.data.mem = cw.data.mem ∧ c1.data.regs xA = L ∧ c1.data.regs xE = L ∧ c1.data.regs regFp = K.fp ∧ c1.data.regs regHp = K.hp0)
      (Post := fun c2 => c2.queries = K.q0 ∧ c2.data.mem = cw.data.mem ∧ c2.data.regs u3 = lebLen (L % 2 ^ 64) ∧ c2.data.regs xE = L ∧ c2.data.regs regFp = K.fp ∧ c2.data.regs regHp = K.hp0)
      (fun _ ⟨hq, _, hxA, _⟩ => ⟨hq, hxA⟩)
      (fun _ _ ⟨_, hmc, _, hxE, hFp, hHp⟩ ⟨hq, hm, hu3, hK⟩ =>
        ⟨hq, hm.trans hmc, hu3, (hK xE (by decide) (by decide)).trans hxE, (hK regFp (by decide) (by decide)).trans hFp, (hK regHp (by decide) (by decide)).trans hHp⟩)
    have hET : ∃ g, DetB (spec := spec) w M p (o + 49) 10
        (fun c2 => c2.queries = K.q0 ∧ c2.data.mem = cw.data.mem ∧ c2.data.regs u3 = lebLen (L % 2 ^ 64) ∧ c2.data.regs xE = L ∧ c2.data.regs regFp = K.fp ∧ c2.data.regs regHp = K.hp0) g
        (fun _ c' => Post6 c') 10 :=
      aStr hbET (fun _ ⟨_, hmc, hu3, hxE, _, hHp⟩ => by
          det_simp [addTot, ldScr, stScr, hmc, hu3, hxE, hHp, hm3]
          and_intros <;> first | exact fits_64 hw (by decide) | exact fits_64 hw (by omega) | exact fits_mono hfh1 (by omega) | exact fits_mono htot_fit (by rw [hbf_len]; omega))
        (fun c2 ⟨hq, hmc, hu3, hxE, hFp, hHp⟩ => by
          let cET := [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xE] ++ addTot u3
          have hmem : (execs cET c2).data.mem = Function.update cw.data.mem (K.hp0 + 3) (tot + (bytesFld 0x7a#8 (b0 :: pq_rest)).length) := by
            det_simp [cET, addTot, ldScr, stScr, hmc, hu3, hxE, hHp, hm3]; congr 1; rw [hbf_len]; omega
          have hav := execs_avoidRegs [regFp, regHp] cET c2 (by rfl)
          exact ⟨(execs_queries cET c2).trans hq, (hav regFp (by decide)).trans hFp, (hav regHp (by decide)).trans hHp, smem_upd3 hMemW hmem⟩)
    have hI := iteFalse (L := 32) (Pre := Mid) hbI (fun _ _ h => h) (detSeqEx (detSeqEx hCp hML) hET (by omega) rfl (t := 90) (by omega))
      (fun _ _ hc => by simp [condHolds, hc.2.2.1, hc.2.2.2.1, hL_ne]) (fun _ _ h => h) rfl (by simp [armE]) (by simp [armE])
    exact detSeqEx hPre hI rfl rfl (by omega)

/-- Postcondition of `stage0ACode`, bundling `RecOutSt` at `hp1`, scratch slots `hp1 + 1 .. 15`,
and `RcTableAt` / `SrkTableAt` in `m1`. -/
structure Stage0APost (w fp hp0 hp1 : Nat) (m0 : Nat → Nat) (q0 a_g totLen : Nat)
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

set_option linter.unusedSimpArgs false in
private theorem segA7_det (o : Nat) (hb : BlockAt p o (segA7Code w o))
    (K : ScanCtx) (hp1 totLen mode : Nat) (rcs : List ReceiverChain) (S_rcs : Nat)
    (hw : 64 ≤ w) (hhp1 : hp1 = K.hp0 + 16 + tblSize rcs) (hfh1 : Fits w (hp1 + 20)) :
    ∃ g7, DetB (spec := spec) w M p o 74
      (fun c => c.queries = K.q0 ∧ c.data.regs regFp = K.fp ∧ c.data.regs regHp = K.hp0 ∧
        SMem K totLen hp1 mode rcs.length rcs S_rcs c) g7
      (fun _ c' => Nonempty (Stage0APost w K.fp K.hp0 hp1 K.m0 K.q0 K.a_g totLen K.isB K.pEk K.pKem
        mode K.remReg K.locReg K.spkU K.opkOpt K.pqspkU rcs S_rcs c')) 220 := by
  obtain ⟨hb0, hb7_1⟩ := blockAt_split (o + 7)
    (a := ldScr 6 xE ++ [.const xF 1, .const u4 8, .const u5 8, .bin .add u4 u4 u5])
    (b := copyScrLoop (o + 7) ++
      ([.const u4 8, .const u5 8, .bin .add u4 u4 u5, .bin .add u4 regHp u4,
        .const u5 6, .bin .add u1 xE u5, .store u1 u4, .const u5 7, .bin .add u1 xE u5, .store u1 u4, .copy regHp xE] ++
        (append17SetupCode w ++ (ldScr 2 u3 ++ (emitField17Code 1 ++ (const768000 u1 ++ [.store regHp u1] ++ ldScr 1 xA ++ [.const xS 1]))))))
    hb (by simp only [segA7Code, List.append_assoc])
  obtain ⟨hbCL, hb7_2⟩ := blockAt_split (o + 15) hb7_1 rfl
  obtain ⟨hbSet, hb7_3⟩ := blockAt_split (o + 26) hb7_2 rfl
  obtain ⟨hbApp, hb7_4⟩ := blockAt_split (o + 41) hb7_3 rfl
  obtain ⟨hbLd2, hb7_5⟩ := blockAt_split (o + 44) hb7_4 rfl
  obtain ⟨hbEm1, hbEnd⟩ := blockAt_split (o + 60) hb7_5 rfl
  let Pre7 : RAMCfg numRegs → Prop := fun c =>
    c.queries = K.q0 ∧ c.data.regs regFp = K.fp ∧ c.data.regs regHp = K.hp0 ∧ SMem K totLen hp1 mode rcs.length rcs S_rcs c
  refine detParamWit (fun c => c.data.mem) fun _ ⟨cw, hPw, hm_eq⟩ => ?_
  subst hm_eq
  obtain ⟨_, _, _, hlow_w, hm1_w, hm2_w, hm3_w, hm4_w, hm5_w, hm6_w, hm8_w, hm9_w, hm10_w, hm11_w, hm12_w, hm13_w, hm14_w, hm15_w, hrc_w⟩ := hPw
  let CInv : Nat → RAMCfg numRegs → Prop := fun k c =>
    k ≤ 15 ∧ c.queries = K.q0 ∧ c.data.regs regFp = K.fp ∧ c.data.regs regHp = K.hp0 ∧
    c.data.regs xE = hp1 ∧ c.data.regs xF = 16 - k ∧ c.data.regs u4 = 16 ∧
    (∀ x, x < hp1 + 1 → c.data.mem x = cw.data.mem x) ∧ (∀ s, 1 ≤ s → s < 16 - k → c.data.mem (hp1 + s) = cw.data.mem (K.hp0 + s))
  have h0 : ∃ g, DetB (spec := spec) w M p o 7 (fun c => Pre7 c ∧ c.data.mem = cw.data.mem) g (fun _ c1 => CInv 15 c1) 7 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb0).mono'
      (fun _ ⟨hP, _⟩ => by det_simp [ldScr, hP.2.2.1]; and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hfh1 (by omega))
      (fun _ _ ⟨⟨hq, hFp, hHp, _⟩, hmc⟩ _ =>
        ⟨le_rfl, by simp [ldScr, execs_queries, hq], by det_simp [ldScr, hFp], by det_simp [ldScr, hHp],
         by det_simp [ldScr, hmc, hHp, hm6_w], by det_simp [ldScr], by det_simp [ldScr],
         fun _ _ => by det_simp [ldScr, hmc], fun _ hs1 hs2 => by omega⟩) le_rfl⟩
  obtain ⟨hbr, hbCB, hj⟩ := loop_parts 6 hbCL
  have hCBody : ∀ k, DetB (spec := spec) w M p ((o + 7) + 1) 6 (CInv (k + 1)) (execs copyScrBody) (fun _ c' => CInv k c') 6 := fun k => by
    by_cases hk : k + 1 ≤ 15
    swap
    · exact (det_vac (spec := spec) (w := w) (M := M) (p := p) ((o + 7) + 1) 6 6 _ (fun _ _ => True)).mono'
        (fun _ hc => hk hc.1) (fun _ _ hc _ => (hk hc.1).elim) le_rfl
    exact (det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hbCB).mono'
      (fun _ ⟨_, _, _, hHp, hxE, hxF, _, _, _⟩ => by
        det_simp [copyScrBody, hHp, hxE, hxF]
        exact ⟨fits_mono hfh1 (by omega), fits_mono hfh1 (by omega), fits_64 hw (by decide), fits_64 hw (by omega)⟩)
      (fun c _ ⟨_, hq, hFp, hHp, hxE, hxF, hu4, hbelow, hcopied⟩ _ => by
        have hsrc : c.data.mem (K.hp0 + (16 - (k + 1))) = cw.data.mem (K.hp0 + (16 - (k + 1))) := hbelow _ (by omega)
        exact ⟨by omega, by simp [copyScrBody, execs_queries, hq], by det_simp [copyScrBody, hFp],
          by det_simp [copyScrBody, hHp], by det_simp [copyScrBody, hxE], by det_simp [copyScrBody, hxF]; omega, by det_simp [copyScrBody, hu4],
          fun x hx => by det_simp [copyScrBody, hHp, hxE, hxF, show x ≠ hp1 + (16 - (k + 1)) by omega]; exact hbelow x hx,
          fun s hs1 hs2 => by
            det_simp [copyScrBody, hHp, hxE, hxF, hsrc]
            split_ifs with h
            · rw [show s = 16 - (k + 1) by omega]
            · exact hcopied s hs1 (by omega)⟩) le_rfl
  have hCL : ∃ g, DetB (spec := spec) w M p (o + 7) 8 (CInv 15) g (fun _ c' => CInv 0 c') _ :=
    ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq xF u4) CInv hbr hj (fun _ _ _ hI => hI)
      (fun _ _ hI => by simp [condHolds, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1])
      (fun _ _ _ hI => by have := hI.1; simp [condHolds, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1]; omega) hCBody 15⟩
  have hFinish : ∃ gF, DetB (spec := spec) w M p (o + 15) 59 (CInv 0) gF
      (fun _ c' => Nonempty (Stage0APost w K.fp K.hp0 hp1 K.m0 K.q0 K.a_g totLen K.isB K.pEk K.pKem
        mode K.remReg K.locReg K.spkU K.opkOpt K.pqspkU rcs S_rcs c')) 80 :=
    detParamWit (fun c => c.data.mem) fun _ ⟨cL, hCL0, hm_eqL⟩ => by
      subst hm_eqL
      let m1 := Function.update (Function.update cL.data.mem (hp1 + 6) (K.hp0 + 16)) (hp1 + 7) (K.hp0 + 16)
      have hm1_below : ∀ x, x < hp1 → m1 x = cw.data.mem x := fun x hx => by
        simp only [m1, Function.update_apply, show x ≠ hp1 + 7 by omega, show x ≠ hp1 + 6 by omega, ↓reduceIte]
        exact hCL0.2.2.2.2.2.2.2.1 x (by omega)
      have hm1_scr : ∀ s, 1 ≤ s → s < 16 → s ≠ 6 → s ≠ 7 → m1 (hp1 + s) = cw.data.mem (K.hp0 + s) := fun s h1 h16 h6 h7 => by
        simp only [m1, Function.update_apply, show hp1 + s ≠ hp1 + 7 by omega, show hp1 + s ≠ hp1 + 6 by omega, ↓reduceIte]
        exact hCL0.2.2.2.2.2.2.2.2 s h1 (by simpa using h16)
      have hSet : ∃ g, DetB (spec := spec) w M p (o + 15) 11 (fun c => CInv 0 c ∧ c.data.mem = cL.data.mem) g
          (fun _ c1 => c1.queries = K.q0 ∧ c1.data.regs regFp = K.fp ∧ c1.data.regs regHp = hp1 ∧ c1.data.mem = m1) 11 :=
        ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 15) hbSet).mono'
          (fun _ ⟨⟨_, _, _, hHp, hxE, _⟩, _⟩ => by det_simp [hHp, hxE]; and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hfh1 (by omega))
          (fun _ _ ⟨⟨_, hq, hFp, hHp, hxE, _⟩, hmc⟩ _ => ⟨hq, by det_simp [hFp], by det_simp [hxE], by det_simp [hmc, hHp, hxE]; rfl⟩) le_rfl⟩
      have hApp : ∃ g, DetB (spec := spec) w M p (o + 26) 15
          (fun c => c.queries = K.q0 ∧ c.data.regs regFp = K.fp ∧ c.data.regs regHp = hp1 ∧ c.data.mem = m1) g
          (fun _ c' => AppendSt17 w K.fp hp1 m1 K.q0 [] c' ∧ ∀ k, k < 16 → c'.data.mem (hp1 + k) = m1 (hp1 + k)) 15 :=
        ⟨_, append17Setup_det (spec := spec) (M := M) (o + 26) hbApp K.fp hp1 m1 K.q0 hw (fits_mono hfh1 (by omega))⟩
      have hLd2 : ∃ g, DetB (spec := spec) w M p (o + 41) 3
          (fun c2 => AppendSt17 w K.fp hp1 m1 K.q0 [] c2 ∧ ∀ k, k < 16 → c2.data.mem (hp1 + k) = m1 (hp1 + k)) g
          (fun _ c3 => (AppendSt17 w K.fp hp1 m1 K.q0 [] c3 ∧ c3.data.regs u3 = K.isB.toNat) ∧ ∀ k, k < 16 → c3.data.mem (hp1 + k) = m1 (hp1 + k)) 3 :=
        aStr hbLd2 (fun _ ⟨hA, _⟩ => by det_simp [ldScr, hA.2.2.1]; exact ⟨fits_64 hw (by decide), fits_mono hfh1 (by omega)⟩)
          (fun c2 ⟨⟨hq, hFp, hHp, hW, hM, hB, hD, hP, hlow, hbits, hinv⟩, hscr⟩ => by
            have hm2 := (hscr 2 (by decide)).trans ((hm1_scr 2 (by decide) (by decide) (by decide) (by decide)).trans hm2_w)
            have hav := execs_avoidRegs [regFp, regHp, xW, xMask, xB, xD, xP] (ldScr 2 u3) c2 (by rfl)
            exact ⟨⟨⟨(execs_queries (ldScr 2 u3) c2).trans hq, (hav regFp (by decide)).trans hFp, (hav regHp (by decide)).trans hHp,
              (hav xW (by decide)).trans hW, (hav xMask (by decide)).trans hM, (hav xB (by decide)).trans hB,
              (hav xD (by decide)).trans hD, (hav xP (by decide)).trans hP, hlow, hbits, hinv⟩, by det_simp [ldScr, hHp, hm2]⟩, hscr⟩)
      have hEm1 := detLiftEx
        (emitField17_det (spec := spec) (M := M) (o + 44) 1 hbEm1 K.fp hp1 K.isB.toNat m1 K.q0 [] [K.isB] hw
          le_rfl (by decide) (by cases K.isB <;> decide) rfl
          (fun t ht => by match t, ht with | 0, _ => cases K.isB <;> rfl | n + 1, h => omega)
          (fits_64 hw (by decide)) (by simp only [List.length_nil, Nat.zero_div]; exact fits_mono hfh1 (by omega)))
        (Pre' := fun c3 => (AppendSt17 w K.fp hp1 m1 K.q0 [] c3 ∧ c3.data.regs u3 = K.isB.toNat) ∧ ∀ k, k < 16 → c3.data.mem (hp1 + k) = m1 (hp1 + k))
        (Post := fun c4 => AppendSt17 w K.fp hp1 m1 K.q0 [K.isB] c4 ∧ ∀ k, k < 16 → c4.data.mem (hp1 + k) = m1 (hp1 + k))
        (fun _ h => h.1) (fun _ _ ⟨_, hscr⟩ ⟨hA', hbelow17, _⟩ => ⟨by simpa using hA', fun k hk16 => (hbelow17 (hp1 + k) (by omega)).trans (hscr k hk16)⟩)
      have hEnd : ∃ g, DetB (spec := spec) w M p (o + 60) 14
          (fun c4 => AppendSt17 w K.fp hp1 m1 K.q0 [K.isB] c4 ∧ ∀ k, k < 16 → c4.data.mem (hp1 + k) = m1 (hp1 + k)) g
          (fun _ c' => Nonempty (Stage0APost w K.fp K.hp0 hp1 K.m0 K.q0 K.a_g totLen K.isB K.pEk K.pKem
            mode K.remReg K.locReg K.spkU K.opkOpt K.pqspkU rcs S_rcs c')) 14 :=
        aStr hbEnd (fun _ ⟨hA, _⟩ => by det_simp [const768000, ldScr, hA.2.2.1]; and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hfh1 (by omega))
          (fun c4 ⟨⟨hq, hFp, hHp, hW, hM, hB, hD, hP, hlow, hbits, hinv⟩, hscr⟩ => by
            let code := const768000 u1 ++ [.store regHp u1] ++ ldScr 1 xA ++ [.const xS 1]
            have hmem : (execs code c4).data.mem = Function.update c4.data.mem hp1 768000 := by det_simp [code, const768000, ldScr, hHp]; rfl
            have hav := execs_avoidRegs [regFp, regHp, xW, xMask, xB, xD, xP] code c4 (by rfl)
            have hsc : ∀ s, 1 ≤ s → s < 16 → s ≠ 6 → s ≠ 7 → (execs code c4).data.mem (hp1 + s) = cw.data.mem (K.hp0 + s) :=
              fun s h1 h16 h6 h7 => by rw [hmem, Function.update_of_ne (by omega)]; exact (hscr s h16).trans (hm1_scr s h1 h16 h6 h7)
            have hscr1 : c4.data.mem (hp1 + 1) = K.a_g := (hscr 1 (by decide)).trans ((hm1_scr 1 (by decide) (by decide) (by decide) (by decide)).trans hm1_w)
            refine ⟨⟨m1, ⟨⟨(execs_queries code c4).trans hq,
                (hav regFp (by decide)).trans hFp, (hav regHp (by decide)).trans hHp,
                (hav xW (by decide)).trans hW, (hav xMask (by decide)).trans hM,
                (hav xB (by decide)).trans hB, (hav xD (by decide)).trans hD,
                by simpa only [fl_nil, List.take_nil, List.length_singleton, List.length_nil] using (hav xP (by decide)).trans hP,
                fun x hx => by rw [hmem, Function.update_of_ne (by omega)]; exact hlow x hx,
                fun i hi => by
                  obtain rfl : i = 0 := by simp [fl_nil] at hi; omega
                  have hb0 := hbits 0 (by simp); unfold sb at hb0 ⊢
                  rw [hmem, Nat.zero_div, Nat.add_zero, Function.update_of_ne (by omega)]; simpa [fl_nil] using hb0,
                by simp only [List.take_nil, fl_nil, List.length_singleton, Nat.div_eq_of_lt (show 1 < w by omega),
                     Nat.add_zero, Nat.mod_eq_of_lt (show 1 < w by omega)] at hinv ⊢
                   rw [hmem, Function.update_of_ne (by omega)]; exact hinv⟩,
              by rw [hmem]; simp [recCapBytes, sRem]⟩,
              by det_simp [code, const768000, ldScr, hHp, show hp1 + 1 ≠ hp1 by omega, hscr1],
              by det_simp [code, const768000, ldScr],
              fun x hx => (hm1_below x (by omega)).trans (hlow_w x hx),
              hrc_w.ext (K.hp0 + 16) S_rcs rcs (fun x _ _ => hm1_below x (by omega)),
              (hsc 1 (by decide) (by decide) (by decide) (by decide)).trans hm1_w,
              (hsc 2 (by decide) (by decide) (by decide) (by decide)).trans hm2_w,
              (hsc 3 (by decide) (by decide) (by decide) (by decide)).trans hm3_w,
              (hsc 4 (by decide) (by decide) (by decide) (by decide)).trans hm4_w,
              (hsc 5 (by decide) (by decide) (by decide) (by decide)).trans hm5_w,
              by rw [hmem, Function.update_of_ne (by omega), hscr 6 (by decide)]; simp [m1, show hp1 + 6 ≠ hp1 + 7 by omega],
              by rw [hmem, Function.update_of_ne (by omega), hscr 7 (by decide)]; simp [m1],
              (hsc 8 (by decide) (by decide) (by decide) (by decide)).trans hm8_w,
              (hsc 9 (by decide) (by decide) (by decide) (by decide)).trans hm9_w,
              (hsc 10 (by decide) (by decide) (by decide) (by decide)).trans hm10_w,
              (hsc 11 (by decide) (by decide) (by decide) (by decide)).trans hm11_w,
              (hsc 12 (by decide) (by decide) (by decide) (by decide)).trans hm12_w,
              (hsc 13 (by decide) (by decide) (by decide) (by decide)).trans hm13_w,
              (hsc 14 (by decide) (by decide) (by decide) (by decide)).trans hm14_w,
              (hsc 15 (by decide) (by decide) (by decide) (by decide)).trans hm15_w⟩⟩)
      exact detSeqEx (detSeqEx (detSeqEx (detSeqEx hSet hApp) hLd2) hEm1) hEnd (by omega) (by omega) (by omega)
  exact detSeqEx (detSeqEx h0 hCL) hFinish (by omega) (by omega) (by omega)

private theorem mkScanTime_le_io :
    ∀ mks : List MessageKeyGenerator, mkScanTime mks ≤ 1 + 500 * (mks.map fun mk => (mk.seed.length + 31) / 32 + 2).sum
  | [] => by simp [mkScanTime]
  | mk :: mks => by simp only [mkScanTime, List.map_cons, List.sum_cons]; have := mkScanTime_le_io mks; omega

private theorem rcScanTime_le_io :
    ∀ rcs : List ReceiverChain, rcScanTime rcs ≤ 1 + 500 * (rcs.map fun rc => 8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum
  | [] => by simp [rcScanTime]
  | rc :: rcs => by simp only [rcScanTime, List.map_cons, List.sum_cons]; have := mkScanTime_le_io rc.messageKeys; have := rcScanTime_le_io rcs; omega

theorem stage0A_time_le_io (g : GhostState Bytes) :
    rcScanTime g.session.receiverChains + 15 * g.session.pqRatchetState.length + 1800 ≤ 500 * ghostStIo g := by
  unfold ghostStIo; have := rcScanTime_le_io g.session.receiverChains; omega

private theorem sessWireBody_tot_eq (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek32 kem1568 : List (BitVec 8)) (g : GhostState Bytes) (hek_len : ek32.length = 32) :
    let isB := partyToBool g.party
    let remWire := match g.session.remoteIdentity with | none => 0 | some _ => 35
    let tot1 := u32FldLen g.session.sessionVersion.toNat + 35 + remWire + 34 + u32FldLen g.session.previousCounter.toNat
    let tot2 := tot1 + scWireLen g.session.senderChain
    let rcsWire := (g.session.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length
    let tot3 := tot2 + rcsWire
    let pendBytes :=
      (if g.session.pendingPreKey then
         let opkB := if isB then [] else match opkOpt with | none => [] | some u => 0x08#8 :: leb u
         let spkB := if isB then [] else i32Fld 0x18#8 spkU
         [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ spkB
       else []).length +
      (if g.session.pendingPreKey && !isB then
         lenFld 0x72#8 (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568))
       else []).length
    let tot4 := tot3 + pendBytes
    let tot5 := tot4 + u32FldLen (if isB then bobR else regB) + u32FldLen (if isB then regB else regA) + 35
    tot5 + (bytesFld 0x7a#8 g.session.pqRatchetState).length =
      (sessWireBody regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g).length := by
  unfold sessWireBody scWireLen; dsimp only
  cases g.session.remoteIdentity <;> cases g.session.senderChain <;> cases opkOpt <;>
    simp only [List.length_append, List.length_cons, List.length_nil, List.Vector.toList_length, u32Fld_length, keyToBytes32_length, hek_len] <;> omega

set_option linter.unusedSimpArgs false in
private theorem sessWireBody_tot3_fit {w : Nat} (hw : 64 ≤ w)
    (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek32 kem1568 : List (BitVec 8)) (g : GhostState Bytes)
    (hregA_lt : regA < 2 ^ 32) (hregB_lt : regB < 2 ^ 32) (hbobR_lt : bobR < 2 ^ 32)
    (hspk_lt : spkU < 2 ^ 32) (hpqspk_lt : pqspkU < 2 ^ 32) (hopk_lt : ∀ u, opkOpt = some u → u < 2 ^ 32)
    (hek_len : ek32.length = 32) (hkem_len : kem1568.length = 1568) (hfG : Fits w (BitCodec.encode g).length) :
    let remWire := match g.session.remoteIdentity with | none => 0 | some _ => 35
    let tot1 := u32FldLen g.session.sessionVersion.toNat + 35 + remWire + 34 + u32FldLen g.session.previousCounter.toNat
    let rcsWire := (g.session.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length
    Fits w (tot1 + scWireLen g.session.senderChain + rcsWire + 1640) := by
  let gA : GhostState Bytes := { g with party := .A, session := { g.session with pendingPreKey := true } }
  have hgA_len : (BitCodec.encode gA).length = (BitCodec.encode g).length := by
    rw [encode_ghostState_eq gA, encode_ghostState_eq g]; dsimp only [gA]; simp only [List.length_append, List.length_singleton]
  have htot_gA := sessWireBody_length_lt hw regA regB bobR spkU pqspkU opkOpt ek32 kem1568 gA
    hregA_lt hregB_lt hbobR_lt hspk_lt hpqspk_lt hopk_lt hek_len hkem_len (by rw [hgA_len]; exact hfG)
  have heqA := sessWireBody_tot_eq regA regB bobR spkU pqspkU opkOpt ek32 kem1568 gA hek_len
  dsimp only [gA, partyToBool] at heqA
  have hpk_ge : ∀ (opkB0 : List (BitVec 8)), 37 ≤
      (if true then
         let opkB := if false then [] else opkB0; let spkB := if false then [] else i32Fld 0x18#8 spkU
         [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ spkB
       else []).length := fun _ => by simp +decide only [ite_true, ite_false, List.length_append, List.length_cons, List.length_nil, hek_len]; omega
  have hkyb_ge : 1575 ≤
      (if true && !false then lenFld 0x72#8 (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)) else []).length := by
    have h1 : (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)).length = 1572 + u32FldLen pqspkU := by
      simp only [List.length_append, List.length_cons, List.length_nil, u32Fld_length, hkem_len]; omega
    simp +decide only [ite_true, lenFld_length, h1, lebLen_1572_add (u32FldLen_le_6 hpqspk_lt)]; omega
  refine fits_mono htot_gA ?_; rw [← heqA]
  cases g.session.remoteIdentity <;> cases opkOpt
  · have := hpk_ge []; (try dsimp only at *); omega
  · rename_i u; have := hpk_ge (0x08#8 :: leb u); (try dsimp only at *); omega
  · have := hpk_ge []; (try dsimp only at *); omega
  · rename_i _ u; have := hpk_ge (0x08#8 :: leb u); (try dsimp only at *); omega

set_option linter.unusedSimpArgs false in
/-- Complete Stage 0 + Stage (a) deterministic spec (`1135` instructions, `≤ 500 * ghostStIo g`
steps). -/
theorem stage0A_det (dst o : Nat) (hb : BlockAt p o (stage0ACode w dst o))
    (fp hp0 hb0 f0 q0 : Nat) (m0 : Nat → Nat)
    (regA regB bobR spkU pqspkU : Nat) (opkOpt : Option Nat)
    (ek kem : List (BitVec 8)) (g : GhostState Bytes)
    (hw : 64 ≤ w) (hdst_fit : Fits w dst)
    (hL : RecordLayout w fp hp0 hb0 dst m0 regA regB bobR spkU pqspkU opkOpt ek kem g)
    (hfh1 : Fits w (hp0 + 16 + tblSize g.session.receiverChains + 20)) :
    let hp1 := hp0 + 16 + tblSize g.session.receiverChains
    let ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
    let kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
    let totLen := (sessWireBody regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g).length
    let isB := partyToBool g.party
    let mode := if !g.session.pendingPreKey then 0 else if isB then 1 else 2
    let remBits := match g.session.remoteIdentity with | none => 1 | some _ => 257
    let S_rcs := 1 + 288 + remBits + 288 + (BitCodec.encode g.session.senderChain).length
    ∃ g0A, DetB (spec := spec) w M p o 1135 (ProPre fp hp0 m0 q0 f0) g0A
      (fun _ c' => Nonempty (Stage0APost w fp hp0 hp1 m0 q0 (rGhost m0 fp dst + 1) totLen isB
        (rEk m0 fp dst) (rKem m0 fp dst) mode
        (if isB then bobR else regB) (if isB then regB else regA) spkU opkOpt pqspkU g.session.receiverChains S_rcs c'))
      (500 * ghostStIo g) := by
  have hw0 : 0 < w := by omega
  set hp1 := hp0 + 16 + tblSize g.session.receiverChains
  set a_g := rGhost m0 fp dst + 1; set isB := partyToBool g.party
  set ek32 := ek.take 32 ++ List.replicate (32 - ek.length) 0#8
  set kem1568 := kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8
  let K : ScanCtx := ⟨fp, hp0, m0, q0, a_g, isB, rEk m0 fp dst, rKem m0 fp dst,
    if isB then bobR else regB, if isB then regB else regA, spkU, opkOpt, pqspkU⟩
  have hek_len : ek32.length = 32 := by simp only [ek32, List.length_append, List.length_take, List.length_replicate]; omega
  have hkem_len : kem1568.length = 1568 := by simp only [kem1568, List.length_append, List.length_take, List.length_replicate]; omega
  have hregA_lt : regA < 2 ^ 32 := by rw [hL.vRegA]; exact Nat.mod_lt _ (by norm_num)
  have hregB_lt : regB < 2 ^ 32 := by rw [hL.vRegB]; exact Nat.mod_lt _ (by norm_num)
  have hbobR_lt : bobR < 2 ^ 32 := by rw [hL.vBobR]; exact Nat.mod_lt _ (by norm_num)
  have hspk_lt : spkU < 2 ^ 32 := by rw [hL.vSpk]; exact Nat.mod_lt _ (by norm_num)
  have hpqspk_lt : pqspkU < 2 ^ 32 := by rw [hL.vPqspk]; exact Nat.mod_lt _ (by norm_num)
  have hopk_lt : ∀ u, opkOpt = some u → u < 2 ^ 32 := fun u hu => by obtain ⟨_, _, _, heq⟩ := hL.opkSome u hu; rw [heq]; exact Nat.mod_lt _ (by norm_num)
  have hremR_lt : K.remReg < 2 ^ 32 := by dsimp only [K]; split_ifs <;> assumption
  have hlocR_lt : K.locReg < 2 ^ 32 := by dsimp only [K]; split_ifs <;> assumption
  have htot_lt := sessWireBody_length_lt hw regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g hregA_lt hregB_lt hbobR_lt hspk_lt hpqspk_lt hopk_lt hek_len hkem_len hL.fGhost
  have hsl0 : SliceAt w m0 a_g hp0 0 (BitCodec.encode g) := SliceAt.of_blob hw0 hL.bGhost hL.fGhost
  rw [encode_ghostState_eq] at hsl0
  have hsl1 := hsl0.right; simp only [List.length_singleton, Nat.zero_add] at hsl1
  set remBits := match g.session.remoteIdentity with | none => 1 | some _ => 257
  have hrem_enc : (BitCodec.encode g.session.remoteIdentity).length = remBits := by
    dsimp only [remBits]; cases g.session.remoteIdentity <;> simp [encode_opt_none, encode_opt_some, encode_idKey_len]
  have hsl2 : SliceAt w m0 a_g hp0 (1 + 288 + remBits + 288)
      (BitCodec.encode g.session.senderChain ++ (BitCodec.encode g.session.receiverChains ++
        ([g.session.pendingPreKey] ++ ((fl g.session.pqRatchetState ++ [false]) ++ (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs))))) := by
    simpa [encode_bv_length, encode_idKey_len, hrem_enc, Nat.add_assoc] using hsl1.right.right.right.right.right
  set S_sc := 1 + 288 + remBits + 288; set S_rcs := S_sc + (BitCodec.encode g.session.senderChain).length
  have hsl3 := hsl2.right; set S_pend := S_rcs + (BitCodec.encode g.session.receiverChains).length
  have hsl4 := hsl3.right; set S_pq := S_pend + 1
  have hsl6 : SliceAt w m0 a_g hp0 S_pq ((fl g.session.pqRatchetState ++ [false]) ++ (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs)) := by
    simpa [List.length_singleton] using hsl4.right
  set remWire := match g.session.remoteIdentity with | none => 0 | some _ => 35
  set tot1 := u32FldLen g.session.sessionVersion.toNat + 35 + remWire + 34 + u32FldLen g.session.previousCounter.toNat
  set tot2 := tot1 + scWireLen g.session.senderChain
  set rcsWire := (g.session.receiverChains.map fun rc => lenFld 0x3a#8 (rcWireBody rc)).flatten.length
  set tot3 := tot2 + rcsWire
  set pendBytes :=
    (if g.session.pendingPreKey then
       let opkB := if isB then [] else match opkOpt with | none => [] | some u => 0x08#8 :: leb u
       let spkB := if isB then [] else i32Fld 0x18#8 spkU
       [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ spkB
     else []).length +
    (if g.session.pendingPreKey && !isB then lenFld 0x72#8 (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)) else []).length
  set tot4 := tot3 + pendBytes
  set tot5 := tot4 + u32FldLen K.remReg + u32FldLen K.locReg + 35
  set tot6 := tot5 + (bytesFld 0x7a#8 g.session.pqRatchetState).length
  have htot6_eq : tot6 = (sessWireBody regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g).length :=
    sessWireBody_tot_eq regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g hek_len
  have htot3_1700 := sessWireBody_tot3_fit hw regA regB bobR spkU pqspkU opkOpt ek32 kem1568 g hregA_lt hregB_lt hbobR_lt hspk_lt hpqspk_lt hopk_lt hek_len hkem_len hL.fGhost
  have htot1_le : tot1 ≤ 120 := by
    have := u32FldLen_le_6 g.session.sessionVersion.isLt; have := u32FldLen_le_6 g.session.previousCounter.isLt
    have : remWire ≤ 35 := by dsimp only [remWire]; cases g.session.remoteIdentity <;> simp
    dsimp only [tot1]; omega
  obtain ⟨hbPro, hbA⟩ := blockAt_split (o + 187) (a := prologueCode w dst o) (b := stageACode w (o + 187)) hb (by simp only [stage0ACode])
  set oS := o + 187
  obtain ⟨hbA1, hbS1⟩ := blockAt_split (oS + 170) (a := segA1Code oS)
    (b := segA2Code (oS + 170) ++ (segA3Code (oS + 255) ++ (segA4Code (oS + 617) ++ (segA5Code (oS + 753) ++ (segA6Code (oS + 814) ++ segA7Code w (oS + 874))))))
    hbA (by simp only [stageACode, List.append_assoc])
  obtain ⟨hbA2, hbS2⟩ := blockAt_split (oS + 255) hbS1 rfl
  obtain ⟨hbA3, hbS3⟩ := blockAt_split (oS + 617) hbS2 rfl
  obtain ⟨hbA4, hbS4⟩ := blockAt_split (oS + 753) hbS3 rfl
  obtain ⟨hbA5, hbS5⟩ := blockAt_split (oS + 814) hbS4 rfl
  obtain ⟨hbA6, hbA7⟩ := blockAt_split (oS + 874) hbS5 rfl
  have hKhp1 : K.hp0 + 16 ≤ hp1 := by dsimp only [K, hp1]; omega
  have hPro := prologue_det (spec := spec) (M := M) dst o hbPro fp hp0 hb0 f0 q0 m0 regA regB bobR spkU pqspkU opkOpt ek kem g hw hdst_fit hL (fits_mono hfh1 (by dsimp only [hp1]; omega))
  have hA1 := segA1_det (spec := spec) (M := M) oS hbA1 K g _ hw (fits_mono hfh1 (by omega)) hsl1
  have hA2 := segA2_det (spec := spec) (M := M) (oS + 170) hbA2 K S_sc tot1 g.session.senderChain _ hw (fits_mono hfh1 (by omega)) hsl2 (fits_64 hw (by omega))
  have hA3 := segA3_det (spec := spec) (M := M) (oS + 255) hbA3 K hp1 S_rcs tot2 g.session.receiverChains _ hw hfh1 rfl (fits_mono htot3_1700 (by omega)) hsl3
  have hA4 := segA4_det (spec := spec) (M := M) (oS + 617) hbA4 K hp1 S_pend tot3 g.session.receiverChains.length g.session.pendingPreKey
    kem1568 ek32 g.session.receiverChains S_rcs _ hw hfh1 hKhp1 hspk_lt hpqspk_lt hopk_lt hek_len hkem_len htot3_1700 hsl4
  set mode := if !g.session.pendingPreKey then 0 else if isB then 1 else 2
  have hA5 := segA5_det (spec := spec) (M := M) (oS + 753) hbA5 K hp1 S_pq tot4 g.session.receiverChains.length mode g.session.receiverChains S_rcs
    hw hfh1 hKhp1 hremR_lt hlocR_lt (fits_mono htot_lt (by rw [← htot6_eq]; dsimp only [tot6, tot5]; omega))
  have hA6 := segA6_det (spec := spec) (M := M) (oS + 814) hbA6 K hp1 S_pq tot5 g.session.receiverChains.length mode g.session.pqRatchetState
    g.session.receiverChains S_rcs _ hw hfh1 hKhp1 (by dsimp only [tot6] at htot6_eq; rw [htot6_eq]; exact htot_lt) hsl6
  have hA7 := segA7_det (spec := spec) (M := M) (oS + 874) hbA7 K hp1 tot6 mode g.session.receiverChains S_rcs hw rfl hfh1
  have htime := stage0A_time_le_io g
  exact detMonoEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx hPro hA1) hA2) hA3) hA4) hA5) hA6) hA7 (by omega) (by omega) (by omega))
    (fun _ h => h) (fun _ _ _ h => by rwa [htot6_eq] at h) le_rfl

end Stage0AProofs

end Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordStageA
