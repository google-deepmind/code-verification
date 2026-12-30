/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.Ghost
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipeAtomSteps

/-!
# Channel Protocol & Framing Helpers for `goroutine_pipe`

Parametric over any Iris camera stack `Extra` providing `GhostVarUR (Nat × Bool)` and
`GhostVarUR Nat`, and importing only the sealed runtime interface
(`CaseStudies.MiniThreadRT.Proofs.Runtime.Interface`).
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipe

open Arm64 Arm64.Process
open AtomSep AtomSep.MtIris AtomSep.ObjLink
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

/-! ## 1. Linked Symbol & Data Addresses for `goroutine_pipe_c.elf` -/

public abbrev readStdinPc   : BitVec 64 := 0x10101f4#64
public abbrev startPc       : BitVec 64 := 0x1010230#64
public abbrev memeqPc       : BitVec 64 := 0x1010240#64
public abbrev mutexLockPc   : BitVec 64 := 0x101026c#64
public abbrev mutexUnlockPc : BitVec 64 := 0x101027c#64
public abbrev chanInitPc    : BitVec 64 := 0x1010284#64
public abbrev chanSendPc    : BitVec 64 := 0x1010298#64
public abbrev chanRecvPc    : BitVec 64 := 0x101036c#64
public abbrev chanClosePc   : BitVec 64 := 0x1010444#64
public abbrev spawnPc       : BitVec 64 := 0x101048c#64
public abbrev prodPc        : BitVec 64 := 0x10104d4#64
public abbrev cMainPc       : BitVec 64 := 0x1010554#64

public abbrev gChAddr       : BitVec 64 := 0x1020680#64
public abbrev gDataAddr     : BitVec 64 := 0x10206a8#64
public abbrev gChBufAddr    : BitVec 64 := 0x10306a8#64
public abbrev gCtxAddr      : BitVec 64 := 0x1030708#64
public abbrev gStackAddr    : BitVec 64 := 0x1030720#64
public abbrev gStackTop     : BitVec 64 := 0x1032720#64
public abbrev gOutAddr      : BitVec 64 := 0x1032720#64

/-- Runtime address table for `goroutine_pipe_c.elf` (only linked symbols populated). -/
@[expose] public def goroutinePipeAddrs : MtRuntimeAddrs where
  startAddr          := startPc
  cMainAddr          := cMainPc
  readStdinLimitAddr := readStdinPc
  spawnAddr          := spawnPc
  memeqAddr          := some memeqPc
  mutexLockAddr      := some mutexLockPc
  mutexUnlockAddr    := some mutexUnlockPc
  chanInitAddr       := some chanInitPc
  chanSendAddr       := some chanSendPc
  chanRecvAddr       := some chanRecvPc
  chanCloseAddr      := some chanClosePc

public abbrev nMu  : AtomSep.MtIris.Namespace := AtomSep.MtIris.nsLeft AtomSep.MtIris.nsRoot
public abbrev nSeq : AtomSep.MtIris.Namespace := AtomSep.MtIris.nsRight AtomSep.MtIris.nsRoot

public theorem nMu_disj_nSeq : nMu.mask ## nSeq.mask :=
  AtomSep.MtIris.nsDisjoint AtomSep.MtIris.nsRoot

public theorem nMu_sub_top : nMu.mask ⊆ (⊤ : CoPset) := AtomSep.MtIris.Namespace.sub_top nMu
public theorem nSeq_sub_top : nSeq.mask ⊆ (⊤ : CoPset) := AtomSep.MtIris.Namespace.sub_top nSeq

/-! ## 2. Parametric Channel Ghost Protocol for `goroutine_pipe` -/

/-- Every message in the in-flight channel queue `q` describes a contiguous slice of `g_data`
    connecting byte offset `startOff` to `endOff`. -/
@[expose] public def pipeMsgList (dataAddr : BitVec 64) (startOff : Nat) : List MtMsg → Nat → Prop
  | [], endOff => startOff = endOff
  | m :: rest, endOff =>
      ∃ clen : Nat,
        m = (dataAddr + BitVec.ofNat 64 startOff, BitVec.ofNat 64 clen, 0#64) ∧
        pipeMsgList dataAddr (startOff + clen) rest endOff

public theorem pipeMsgList_le {dataAddr : BitVec 64} {a b : Nat} {q : List MtMsg}
    (h : pipeMsgList dataAddr a q b) : a ≤ b := by
  induction q generalizing a with
  | nil => simp only [pipeMsgList] at h; omega
  | cons m rest ih =>
    obtain ⟨clen, _, hrest⟩ := h
    have := ih hrest
    omega

public theorem pipeMsgList_append_singleton {dataAddr : BitVec 64} {a b clen : Nat} {q : List MtMsg}
    (h : pipeMsgList dataAddr a q b) :
    pipeMsgList dataAddr a
      (q ++ [(dataAddr + BitVec.ofNat 64 b, BitVec.ofNat 64 clen, 0#64)])
      (b + clen) := by
  induction q generalizing a with
  | nil =>
    simp only [pipeMsgList] at h
    subst h
    exact ⟨clen, rfl, rfl⟩
  | cons m rest ih =>
    obtain ⟨c0, hm, hrest⟩ := h
    exact ⟨c0, hm, ih hrest⟩

section PipeProtocol
variable {Extra : Nat → Iris.GFunctor}
variable [InConstG Extra (GhostVarUR (Nat × Bool))] [InConstG Extra (GhostVarUR Nat)]

/-- Channel user ghost invariant connecting producer `(sentOff, closed)` and consumer `recvOff`
    across the in-flight queue `q`. -/
public def pipeUserGhost (γs γr : Iris.GName) (dataAddr : BitVec 64) (len : Nat)
    (q : List MtMsg) (closed : Bool) : MtIPropFor Extra :=
  iprop(∃ (sentOff recvOff : Nat),
    ghostHalf (Extra := Extra) γs (sentOff, closed) ∗
    ghostHalf (Extra := Extra) γr recvOff ∗
    ⌜sentOff ≤ len ∧ (closed = true → sentOff = len) ∧
      pipeMsgList dataAddr recvOff q sentOff⌝)

/-- Allocate fresh producer/consumer ghost variables `(γs, γr)` and build the initial
    `pipeUserGhost γs γr dataAddr len [] false` alongside the producer and consumer halves. -/
public theorem pipeUserGhost_alloc_fupd (E : CoPset) (dataAddr : BitVec 64) (len : Nat) :
    Iris.BI.Entails (iprop(emp) : MtIPropFor Extra)
      (Iris.fupd E E iprop(∃ (γs γr : Iris.GName),
        pipeUserGhost (Extra := Extra) γs γr dataAddr len [] false ∗
        ghostHalf (Extra := Extra) γs (0, false) ∗
        ghostHalf (Extra := Extra) γr 0)) := by
  mt_start as _
  mt_apply (entails_cut (ghostHalf_alloc_fupd (Extra := Extra) (α := Nat × Bool) E (0, false)))
  mt_splitl []; · mt_frame
  mt_intro hAs; mt_mod hAs as hS; mt_cases hS as ⟨%γs, ⟨hS1, hS2⟩⟩
  mt_apply (entails_cut (ghostHalf_alloc_fupd (Extra := Extra) (α := Nat) E 0))
  mt_splitl []; · mt_frame
  mt_intro hAr; mt_mod hAr as hR; mt_cases hR as ⟨%γr, ⟨hR1, hR2⟩⟩
  mt_modintro
  mt_exists γs, γr
  mt_splitl [hS1, hR1]
  · unfold pipeUserGhost
    mt_exists 0, 0
    mt_splitl [hS1]; · mt_exact hS1
    mt_splitl [hR1]; · mt_exact hR1
    mt_pure; exact ⟨Nat.zero_le _, fun h => Bool.noConfusion h, rfl⟩
  · mt_splitl [hS2]; · mt_exact hS2
    mt_exact hR2

public theorem pipe_send_shift {E : CoPset} {γs γr : Iris.GName} {dataAddr : BitVec 64}
    {len off clen : Nat} (hle : off + clen ≤ len) (q : List MtMsg) (closed : Bool) :
    Iris.BI.Entails
      iprop(ghostHalf (Extra := Extra) γs (off, false) ∗
            pipeUserGhost (Extra := Extra) γs γr dataAddr len q closed)
      (Iris.fupd E E iprop(
        pipeUserGhost (Extra := Extra) γs γr dataAddr len
          (q ++ [(dataAddr + BitVec.ofNat 64 off, BitVec.ofNat 64 clen, 0#64)]) closed ∗
        ghostHalf (Extra := Extra) γs (off + clen, false))) := by
  unfold pipeUserGhost
  mt_start as ⟨hS1, ⟨%sentOff, ⟨%recvOff, ⟨hS2, ⟨hR, %hPure⟩⟩⟩⟩⟩
  mt_apply (pure_observe (ghostHalf_agree (Extra := Extra) γs (off, false) (sentOff, closed)))
  mt_splitl [hS1, hS2]; · mt_frame
  mt_intro %heq hPair; mt_cases hPair as ⟨hS1, hS2⟩
  have hsent : sentOff = off := (Prod.mk.inj heq).1.symm
  have hcl : closed = false := (Prod.mk.inj heq).2.symm
  subst sentOff; subst closed
  mt_apply (entails_cut (ghostHalf_update_fupd (Extra := Extra) E γs (off, false) (off, false) (off + clen, false)))
  mt_splitl [hS1, hS2]; · mt_frame
  mt_intro hU; mt_mod hU as hU'; mt_cases hU' as ⟨hS1', hS2'⟩
  mt_modintro
  mt_splitl [hS1', hR]
  · mt_exists off + clen, recvOff
    mt_splitl [hS1']; · mt_exact hS1'
    mt_splitl [hR]; · mt_exact hR
    mt_pure
    exact ⟨hle, fun h => Bool.noConfusion h, pipeMsgList_append_singleton hPure.2.2⟩
  · mt_exact hS2'

public theorem pipe_close_shift {E : CoPset} {γs γr : Iris.GName} {dataAddr : BitVec 64}
    {len : Nat} (q : List MtMsg) (closed : Bool) :
    Iris.BI.Entails
      iprop(ghostHalf (Extra := Extra) γs (len, false) ∗
            pipeUserGhost (Extra := Extra) γs γr dataAddr len q closed)
      (Iris.fupd E E iprop(pipeUserGhost (Extra := Extra) γs γr dataAddr len q true ∗ emp)) := by
  unfold pipeUserGhost
  mt_start as ⟨hS1, ⟨%sentOff, ⟨%recvOff, ⟨hS2, ⟨hR, %hPure⟩⟩⟩⟩⟩
  mt_apply (pure_observe (ghostHalf_agree (Extra := Extra) γs (len, false) (sentOff, closed)))
  mt_splitl [hS1, hS2]; · mt_frame
  mt_intro %heq hPair; mt_cases hPair as ⟨hS1, hS2⟩
  have hsent : sentOff = len := (Prod.mk.inj heq).1.symm
  subst sentOff
  mt_apply (entails_cut (ghostHalf_update_fupd (Extra := Extra) E γs (len, false) (len, closed) (len, true)))
  mt_splitl [hS1, hS2]; · mt_frame
  mt_intro hU; mt_mod hU as hU'; mt_cases hU' as ⟨hS1', _⟩
  mt_modintro
  mt_splitl [hS1', hR]
  · mt_exists len, recvOff
    mt_splitl [hS1']; · mt_exact hS1'
    mt_splitl [hR]; · mt_exact hR
    mt_pure
    exact ⟨Nat.le_refl _, fun _ => rfl, hPure.2.2⟩
  · mt_frame

public theorem pipe_recv_some_shift {E : CoPset} {γs γr : Iris.GName} {dataAddr : BitVec 64}
    {len outLen : Nat} (m : MtMsg) (q' : List MtMsg) (closed : Bool) :
    Iris.BI.Entails
      iprop(ghostHalf (Extra := Extra) γr outLen ∗
            pipeUserGhost (Extra := Extra) γs γr dataAddr len (m :: q') closed)
      (Iris.fupd E E iprop(
        pipeUserGhost (Extra := Extra) γs γr dataAddr len q' closed ∗
        (∃ clen : Nat,
          ⌜outLen + clen ≤ len ∧
            m = (dataAddr + BitVec.ofNat 64 outLen, BitVec.ofNat 64 clen, 0#64)⌝ ∗
          ghostHalf (Extra := Extra) γr (outLen + clen)))) := by
  unfold pipeUserGhost
  mt_start as ⟨hR1, ⟨%sentOff, ⟨%recvOff, ⟨hS, ⟨hR2, %hPure⟩⟩⟩⟩⟩
  mt_apply (pure_observe (ghostHalf_agree (Extra := Extra) γr outLen recvOff))
  mt_splitl [hR1, hR2]; · mt_frame
  mt_intro %heq hPair; mt_cases hPair as ⟨hR1, hR2⟩
  subst recvOff
  obtain ⟨hsent_le, hcl_eq, clen, hm, hrest⟩ := hPure
  have hle_sent : outLen + clen ≤ sentOff := pipeMsgList_le hrest
  mt_apply (entails_cut (ghostHalf_update_fupd (Extra := Extra) E γr outLen outLen (outLen + clen)))
  mt_splitl [hR1, hR2]; · mt_frame
  mt_intro hU; mt_mod hU as hU'; mt_cases hU' as ⟨hR1', hR2'⟩
  mt_modintro
  mt_splitl [hS, hR1']
  · mt_exists sentOff, outLen + clen
    mt_splitl [hS]; · mt_exact hS
    mt_splitl [hR1']; · mt_exact hR1'
    mt_pure
    exact ⟨hsent_le, hcl_eq, hrest⟩
  · mt_exists clen
    mt_splitl []; · mt_pure; exact ⟨Nat.le_trans hle_sent hsent_le, hm⟩
    mt_exact hR2'

public theorem pipe_recv_closed_shift {E : CoPset} {γs γr : Iris.GName} {dataAddr : BitVec 64}
    {len outLen : Nat} :
    Iris.BI.Entails
      iprop(ghostHalf (Extra := Extra) γr outLen ∗
            pipeUserGhost (Extra := Extra) γs γr dataAddr len [] true)
      (Iris.fupd E E iprop(
        pipeUserGhost (Extra := Extra) γs γr dataAddr len [] true ∗
        (⌜outLen = len⌝ ∗ ghostHalf (Extra := Extra) γr outLen))) := by
  unfold pipeUserGhost
  mt_start as ⟨hR1, ⟨%sentOff, ⟨%recvOff, ⟨hS, ⟨hR2, %hPure⟩⟩⟩⟩⟩
  mt_apply (pure_observe (ghostHalf_agree (Extra := Extra) γr outLen recvOff))
  mt_splitl [hR1, hR2]; · mt_frame
  mt_intro %heq hPair; mt_cases hPair as ⟨hR1, hR2⟩
  subst recvOff
  obtain ⟨hsent_le, hcl_eq, hnil⟩ := hPure
  have hsent : sentOff = len := hcl_eq rfl
  have hout : outLen = len := by simp only [pipeMsgList] at hnil; omega
  mt_modintro
  mt_splitl [hS, hR2]
  · mt_exists sentOff, outLen
    mt_splitl [hS]; · mt_exact hS
    mt_splitl [hR2]; · mt_exact hR2
    mt_pure
    exact ⟨hsent_le, hcl_eq, hnil⟩
  · mt_splitl []; · mt_pure; exact hout
    mt_exact hR1

end PipeProtocol

/-! ## 3. Message & Stack-Frame Splitting Helpers -/

public theorem mod16_sub {x c : BitVec 64} (hx : x.toNat % 16 = 0) (hc : c.toNat % 16 = 0) :
    (x - c).toNat % 16 = 0 := by bv_omega

public theorem ptsToBytes_split_mid {Extra : Nat → Iris.GFunctor}
    {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    {off n : Nat} (hle : off + n ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq bs =
      iprop(ptsToBytes addr dq (bs.take off) ∗
            ptsToBytes (addr + BitVec.ofNat 64 off) dq ((bs.drop off).take n) ∗
            ptsToBytes (addr + BitVec.ofNat 64 (off + n)) dq (bs.drop (off + n))) := by
  have h1 := ptsToBytes_split_at (Extra := Extra) addr dq bs off (by omega) h64
  have h2 := ptsToBytes_split_at (Extra := Extra) (addr + BitVec.ofNat 64 off) dq
    (bs.drop off) n (by simp; omega) (by simp; omega)
  rw [h1, h2, List.drop_drop,
      show addr + BitVec.ofNat 64 off + BitVec.ofNat 64 n = addr + BitVec.ofNat 64 (off + n) by bv_omega]

public theorem ptsToBytes_split_8_8 {Extra : Nat → Iris.GFunctor}
    {addr : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length = 16) :
    ptsToBytes (Extra := Extra) addr (.own 1) bs ⊢
      iprop(∃ v0 v1 : BitVec 64, ptsTo64 addr (.own 1) v0 ∗ ptsTo64 (addr + 8#64) (.own 1) v1) := by
  have h1 := ptsToBytes_split_ptsTo64 (Extra := Extra) addr (.own 1) bs (by omega) (by omega)
  have h2 := ptsToBytes_split_ptsTo64 (Extra := Extra) (addr + 8#64) (.own 1) (bs.drop 8)
    (by simp [hlen]) (by simp [hlen])
  have hnil : (bs.drop 8).drop 8 = [] := by
    rw [List.eq_nil_iff_length_eq_zero]; simp [hlen]
  rw [h1, h2, hnil, ptsToBytes_nil, mtIProp_eq_of_bientails BI.sep_emp]
  mt_start as ⟨h0, h1⟩
  mt_exists Arm64.word64OfBytesLE bs 0, Arm64.word64OfBytesLE (bs.drop 8) 0
  mt_frame

public theorem ptsToMsg_of_ptsToBytes24 {Extra : Nat → Iris.GFunctor}
    {addr : BitVec 64} {dq : DFrac} (bs : List (BitVec 8)) (hlen : bs.length = 24) :
    ptsToBytes (Extra := Extra) addr dq bs ⊢
      iprop(∃ m : MtMsg, ptsToMsg (Extra := Extra) addr dq m) := by
  have h1 := ptsToBytes_split_ptsTo64 (Extra := Extra) addr dq bs (by omega) (by omega)
  have h2 := ptsToBytes_split_ptsTo64 (Extra := Extra) (addr + 8#64) dq (bs.drop 8)
    (by simp [hlen]) (by simp [hlen])
  have h3 := ptsToBytes_split_ptsTo64 (Extra := Extra) (addr + 16#64) dq ((bs.drop 8).drop 8)
    (by simp [hlen]) (by simp [hlen])
  have hnil : ((bs.drop 8).drop 8).drop 8 = [] := by
    rw [List.eq_nil_iff_length_eq_zero]; simp [hlen]
  rw [h1, h2, show addr + 8#64 + 8#64 = addr + 16#64 by bv_omega,
      h3, hnil, ptsToBytes_nil, mtIProp_eq_of_bientails BI.sep_emp]
  mt_start as ⟨h0, ⟨h1, h2⟩⟩
  mt_exists (Arm64.word64OfBytesLE bs 0, Arm64.word64OfBytesLE (bs.drop 8) 0,
    Arm64.word64OfBytesLE ((bs.drop 8).drop 8) 0)
  rw [ptsToMsg_def]
  mt_frame

public theorem ptsToBytes_join4_32 {Extra : Nat → Iris.GFunctor}
    {addr : BitVec 64} {v0 v1 v2 v3 : BitVec 64} :
    iprop(ptsTo64 (Extra := Extra) addr (.own 1) v0 ∗
          ptsTo64 (addr + 8#64) (.own 1) v1 ∗
          ptsTo64 (addr + 16#64) (.own 1) v2 ∗
          ptsTo64 (addr + 24#64) (.own 1) v3) ⊢
      iprop(∃ bs : List (BitVec 8), ⌜bs.length = 32⌝ ∗ ptsToBytes addr (.own 1) bs) := by
  let bs : List (BitVec 8) := leBytes64 v0 ++ leBytes64 v1 ++ leBytes64 v2 ++ leBytes64 v3
  have hlen : bs.length = 32 := by simp [bs, leBytes64]
  mt_start as ⟨h0, ⟨h1, ⟨h2, h3⟩⟩⟩
  mt_exists bs
  mt_splitl []; · mt_pure; exact hlen
  have heq' : iprop(ptsTo64 (Extra := Extra) addr (.own 1) v0 ∗
      ptsTo64 (addr + 8#64) (.own 1) v1 ∗
      ptsTo64 (addr + 16#64) (.own 1) v2 ∗
      ptsTo64 (addr + 24#64) (.own 1) v3) ⊢ ptsToBytes addr (.own 1) bs := by
    have h1 := ptsToBytes_append (Extra := Extra) addr (.own 1)
      (leBytes64 v0 ++ leBytes64 v1 ++ leBytes64 v2) (leBytes64 v3) (by simp [leBytes64])
    have h2 := ptsToBytes_append (Extra := Extra) addr (.own 1)
      (leBytes64 v0 ++ leBytes64 v1) (leBytes64 v2) (by simp [leBytes64])
    have h3 := ptsToBytes_append (Extra := Extra) addr (.own 1)
      (leBytes64 v0) (leBytes64 v1) (by simp [leBytes64])
    simp only [bs]
    rw [h1, h2, h3,
        show (leBytes64 v0 ++ leBytes64 v1 ++ leBytes64 v2).length = 24 from rfl,
        show (leBytes64 v0 ++ leBytes64 v1).length = 16 from rfl,
        show (leBytes64 v0).length = 8 from rfl,
        ptsToBytes_leBytes64_eq, ptsToBytes_leBytes64_eq, ptsToBytes_leBytes64_eq, ptsToBytes_leBytes64_eq]
    mt_start as ⟨a, ⟨b, ⟨c, d⟩⟩⟩; mt_frame
  mt_apply heq'; mt_frame

public theorem ptsToBytes_split_frame64 {Extra : Nat → Iris.GFunctor}
    {sp : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length = 64) :
    ptsToBytes (Extra := Extra) sp (.own 1) bs ⊢
      iprop(∃ (v0 v2 v3 v4 v5 v6 v7 : BitVec 64),
        ptsTo64 sp (.own 1) v0 ∗
        ptsTo64 (sp + 0x10#64) (.own 1) v2 ∗ ptsTo64 (sp + 0x18#64) (.own 1) v3 ∗
        ptsTo64 (sp + 0x20#64) (.own 1) v4 ∗ ptsTo64 (sp + 0x28#64) (.own 1) v5 ∗
        ptsTo64 (sp + 0x30#64) (.own 1) v6 ∗ ptsTo64 (sp + 0x38#64) (.own 1) v7) := by
  have hs0 := ptsToBytes_split_at (Extra := Extra) sp (.own 1) bs 16 (by omega) (by omega)
  have hs1 := ptsToBytes_split_at (Extra := Extra) (sp + 0x10#64) (.own 1) (bs.drop 16) 16
    (by simp [hlen]) (by simp [hlen])
  have hs2 := ptsToBytes_split_at (Extra := Extra) (sp + 0x20#64) (.own 1) ((bs.drop 16).drop 16) 16
    (by simp [hlen]) (by simp [hlen])
  rw [hs0, hs1,
      show sp + 0x10#64 + 16#64 = sp + 0x20#64 by bv_omega, hs2,
      show sp + 0x20#64 + 16#64 = sp + 0x30#64 by bv_omega]
  mt_start as ⟨hA, ⟨hB, ⟨hC, hD⟩⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_8_8 (Extra := Extra) (addr := sp) (bs := bs.take 16) (by simp only [List.length_take, hlen]; omega)))
  mt_splitl [hA]; · mt_exact hA
  mt_intro hA'; mt_cases hA' as ⟨%v0, ⟨%v1, ⟨h0, _⟩⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_8_8 (Extra := Extra) (addr := sp + 0x10#64) (bs := (bs.drop 16).take 16) (by simp only [List.length_take, List.length_drop, hlen]; omega)))
  mt_splitl [hB]; · mt_exact hB
  mt_intro hB'; mt_cases hB' as ⟨%v2, ⟨%v3, ⟨h2, h3⟩⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_8_8 (Extra := Extra) (addr := sp + 0x20#64) (bs := ((bs.drop 16).drop 16).take 16) (by simp only [List.length_take, List.length_drop, hlen]; omega)))
  mt_splitl [hC]; · mt_exact hC
  mt_intro hC'; mt_cases hC' as ⟨%v4, ⟨%v5, ⟨h4, h5⟩⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_8_8 (Extra := Extra) (addr := sp + 0x30#64) (bs := ((bs.drop 16).drop 16).drop 16) (by simp only [List.length_drop, hlen])))
  mt_splitl [hD]; · mt_exact hD
  mt_intro hD'; mt_cases hD' as ⟨%v6, ⟨%v7, ⟨h6, h7⟩⟩⟩
  rw [show sp + 0x10#64 + 8#64 = sp + 0x18#64 by bv_omega,
      show sp + 0x20#64 + 8#64 = sp + 0x28#64 by bv_omega,
      show sp + 0x30#64 + 8#64 = sp + 0x38#64 by bv_omega]
  mt_exists v0, v2, v3, v4, v5, v6, v7
  mt_frame

public theorem ptsToBytes_split_frame80 {Extra : Nat → Iris.GFunctor}
    {sp : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length = 80) :
    ptsToBytes (Extra := Extra) sp (.own 1) bs ⊢
      iprop(∃ (m : MtMsg) (v4 v5 v6 v7 v8 v9 : BitVec 64),
        ptsToMsg (Extra := Extra) (sp + 8#64) (.own 1) m ∗
        ptsTo64 (sp + 0x20#64) (.own 1) v4 ∗ ptsTo64 (sp + 0x28#64) (.own 1) v5 ∗
        ptsTo64 (sp + 0x30#64) (.own 1) v6 ∗ ptsTo64 (sp + 0x38#64) (.own 1) v7 ∗
        ptsTo64 (sp + 0x40#64) (.own 1) v8 ∗ ptsTo64 (sp + 0x48#64) (.own 1) v9) := by
  have hs0 := ptsToBytes_split_at (Extra := Extra) sp (.own 1) bs 8 (by omega) (by omega)
  have hs1 := ptsToBytes_split_at (Extra := Extra) (sp + 8#64) (.own 1) (bs.drop 8) 24 (by simp [hlen]) (by simp [hlen])
  have hs2 := ptsToBytes_split_at (Extra := Extra) (sp + 0x20#64) (.own 1) ((bs.drop 8).drop 24) 16 (by simp [hlen]) (by simp [hlen])
  have hs3 := ptsToBytes_split_at (Extra := Extra) (sp + 0x30#64) (.own 1) (((bs.drop 8).drop 24).drop 16) 16 (by simp [hlen]) (by simp [hlen])
  rw [hs0, hs1, show sp + 8#64 + 24#64 = sp + 0x20#64 by bv_omega,
      hs2, show sp + 0x20#64 + 16#64 = sp + 0x30#64 by bv_omega,
      hs3, show sp + 0x30#64 + 16#64 = sp + 0x40#64 by bv_omega]
  mt_start as ⟨_, ⟨hMsg, ⟨hA, ⟨hB, hC⟩⟩⟩⟩
  mt_apply (entails_cut (ptsToMsg_of_ptsToBytes24 (Extra := Extra) (addr := sp + 8#64) (dq := .own 1) ((bs.drop 8).take 24) (by simp only [List.length_take, List.length_drop, hlen]; omega)))
  mt_splitl [hMsg]; · mt_exact hMsg
  mt_intro hM'; mt_cases hM' as ⟨%m, hM⟩
  mt_apply (entails_cut (ptsToBytes_split_8_8 (Extra := Extra) (addr := sp + 0x20#64) (bs := ((bs.drop 8).drop 24).take 16) (by simp only [List.length_take, List.length_drop, hlen]; omega)))
  mt_splitl [hA]; · mt_exact hA
  mt_intro hA'; mt_cases hA' as ⟨%v4, ⟨%v5, ⟨h4, h5⟩⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_8_8 (Extra := Extra) (addr := sp + 0x30#64) (bs := (((bs.drop 8).drop 24).drop 16).take 16) (by simp only [List.length_take, List.length_drop, hlen]; omega)))
  mt_splitl [hB]; · mt_exact hB
  mt_intro hB'; mt_cases hB' as ⟨%v6, ⟨%v7, ⟨h6, h7⟩⟩⟩
  mt_apply (entails_cut (ptsToBytes_split_8_8 (Extra := Extra) (addr := sp + 0x40#64) (bs := (((bs.drop 8).drop 24).drop 16).drop 16) (by simp only [List.length_drop, hlen])))
  mt_splitl [hC]; · mt_exact hC
  mt_intro hC'; mt_cases hC' as ⟨%v8, ⟨%v9, ⟨h8, h9⟩⟩⟩
  rw [show sp + 0x20#64 + 8#64 = sp + 0x28#64 by bv_omega,
      show sp + 0x30#64 + 8#64 = sp + 0x38#64 by bv_omega,
      show sp + 0x40#64 + 8#64 = sp + 0x48#64 by bv_omega]
  mt_exists m, v4, v5, v6, v7, v8, v9
  mt_frame

end CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipe
