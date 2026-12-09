/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.Varint
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLen

/-!
# SPQR `prost::Message::encoded_len` Clone Transfers (`Cli.SpqrSendEncodedLenLeaf`)

Transfers `0-sorry` `AbiCallOk` contracts (`prostEncodedLenSpec`) for all 16 SPQR
`Message::encoded_len` atoms in `GeneratedLean.CliAtoms` from the byte- and reloc-shape-identical
atoms proved in `LibsignalBinary.Proofs.Spqr.ProtoEncodedLen*` via a single `rebindPlAtoms`
placement bijection (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded
  maskDeadSyms noDeadSymRelocs codeAtomLoaded_maskDeadSyms dataAtomRealizesSlice
  dataAtomRealizesBytes)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder ProtoPolynomialEncoder
  ProtoPolynomialDecoder ChainEpochPB ChainPB V1State)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx
  encLenPolyEncoderAtom encLenPolyDecoderAtom encLenKeysUnsampledAtom encLenHeaderSentAtom
  encLenEkSentAtom encLenEkSentCt1ReceivedAtom encLenNoHeaderReceivedAtom encLenHeaderReceivedAtom
  encLenCt1SentAtom encLenCt1SentEkReceivedAtom encLenCt2SentAtom encLenChunkedHeaderSentAtom
  encLenChunkedCt1SampledAtom encLenChainEpochAtom encLenChainAtom encLenV1StateAtom
  encLenV1StateJtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (ProtoPolyEncoderOwn ProtoPolyDecoderOwn
  ChainEpochPBOwn ChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolynomialEncoderPBOwn PolynomialDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn UnchunkedHeaderSentPBOwn UnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn UnchunkedNoHeaderReceivedPBOwn UnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn UnchunkedCt2SentPBOwn
  ChunkedHeaderSentPBOwn ChunkedCt1SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (prostEncodedLenSpec
  protoPolyEncoderEncodedLen protoPolyDecoderEncodedLen
  polyEncoder_encodedLen_eq polyDecoder_encodedLen_eq)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (remapAtomId remapReloc remapTargetInj
  rebindPlAtoms codeAtomLoaded_rebindAtoms)

/-! ## 1. Unified `rebindPlAtoms` Placement Transfer & Ownership Bridges -/

private def setSymPl (pl : LinkPlacement) (s : String) (addr : BitVec 64) : LinkPlacement :=
  { pl with symAddr := fun x => if x == s then addr else pl.symAddr x }

private theorem codeAtomLoaded_setSymPl {a : CodeAtom} {pl : LinkPlacement}
    {s : String} {addr : BitVec 64} (hno : noDeadSymRelocs [s] a.relocs = true := by decide) :
    CodeAtomLoaded a pl = CodeAtomLoaded a (setSymPl pl s addr) := by
  have hmask : maskDeadSyms pl [s] = maskDeadSyms (setSymPl pl s addr) [s] := by
    cases pl
    simp only [maskDeadSyms, setSymPl, List.contains_cons, List.contains_nil, Bool.or_false]
    congr 1; funext x; by_cases hx : x = s <;> simp [hx]
  rw [codeAtomLoaded_maskDeadSyms hno, hmask, ← codeAtomLoaded_maskDeadSyms hno]

private def collectRelocPairs (c s : CodeAtom) : List (AtomId × AtomId) :=
  (c.relocs.zip s.relocs).filterMap fun (rc, rs) =>
    match rc.target, rs.target with
    | .atom idC _, .atom idS _ => some (idS, idC)
    | _, _ => none

private def encLenAtomPairs : List (CodeAtom × CodeAtom) := [
  (encLenChainAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenChainAtom),
  (encLenChainEpochAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenEpochAtom),
  (encLenPolyEncoderAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenPolyEncoderAtom),
  (encLenPolyDecoderAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenPolyDecoderAtom),
  (encLenKeysUnsampledAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcKeysUnsampledAtom),
  (encLenHeaderSentAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcHeaderSentAtom),
  (encLenEkSentAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcEkSentAtom),
  (encLenEkSentCt1ReceivedAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcEkSentCt1RecvAtom),
  (encLenNoHeaderReceivedAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcNoHeaderRecvAtom),
  (encLenHeaderReceivedAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcHeaderRecvAtom),
  (encLenCt1SentAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcCt1SentAtom),
  (encLenCt1SentEkReceivedAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcCt1SentEkRecvAtom),
  (encLenCt2SentAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenUcCt2SentAtom),
  (encLenChunkedHeaderSentAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenChHeaderSentAtom),
  (encLenChunkedCt1SampledAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenChCt1SampledAtom),
  (encLenV1StateAtom, LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenV1StateAtom)
]

private def encLenPairs : List (AtomId × AtomId) :=
  (encLenAtomPairs.map fun (p : CodeAtom × CodeAtom) => (p.2.id, p.1.id)) ++
  [(LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenV1StateJtAtom.id, encLenV1StateJtAtom.id)] ++
  (encLenAtomPairs.flatMap fun (p : CodeAtom × CodeAtom) => collectRelocPairs p.1 p.2)

private def encLenPl (pl : LinkPlacement) : LinkPlacement :=
  rebindPlAtoms
    (setSymPl pl LibsignalBinary.Proofs.Spqr.Defs.spqrDecodeVarintSlowSym
      (pl.atomAddr LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowAtom.id))
    encLenPairs

private theorem encLenPl_atomAddr (pl : LinkPlacement) (id : AtomId) :
    (encLenPl pl).atomAddr id = pl.atomAddr (remapAtomId encLenPairs id) := rfl

private theorem codeAtomLoaded_encLen (a1 a2 : CodeAtom) (pl : LinkPlacement)
    (hno : noDeadSymRelocs [LibsignalBinary.Proofs.Spqr.Defs.spqrDecodeVarintSlowSym]
      a1.relocs = true := by decide)
    (hself : remapAtomId encLenPairs a2.id = a1.id := by decide)
    (hbytes : a1.bytes = a2.bytes := by rfl)
    (hrelocs : a1.relocs = a2.relocs.map (remapReloc encLenPairs) := by decide)
    (halign : Nat.max a1.align 4 % Nat.max a2.align 4 = 0 := by decide)
    (hinj : remapTargetInj encLenPairs a2.relocs = true := by decide) :
    CodeAtomLoaded a1 pl ⊢ CodeAtomLoaded a2 (encLenPl pl) := by
  rw [codeAtomLoaded_setSymPl (s := LibsignalBinary.Proofs.Spqr.Defs.spqrDecodeVarintSlowSym)
    (addr := pl.atomAddr LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowAtom.id) hno]
  exact codeAtomLoaded_rebindAtoms a1 a2 _ encLenPairs hself hbytes hrelocs halign hinj

private theorem dataAtomRealizesBytes_noReloc (a1 a2 : ObjDataAtom) (pl1 pl2 : LinkPlacement)
    (base : BitVec 64) (hsz : a1.size = a2.size) (hr1 : a1.relocs = []) (hr2 : a2.relocs = []) :
    ∀ (n off : Nat) (r s : List (BitVec 8)),
      dataAtomRealizesBytes a1 pl1 base n off r s = dataAtomRealizesBytes a2 pl2 base n off r s := by
  intro n; induction n with
  | zero => intro off r s; simp only [dataAtomRealizesBytes, hsz]
  | succ m ih =>
    intro off r s
    simp only [dataAtomRealizesBytes, hsz, hr1, hr2, AtomSep.ObjLink.relocSiteAt, List.find?_nil]
    split
    · rfl
    · cases r <;> cases s <;> simp [ih]

private theorem roDataAtomLoaded_jt_encLen (pl : LinkPlacement) :
    RODataAtomLoaded encLenV1StateJtAtom pl ⊢
      RODataAtomLoaded LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenV1StateJtAtom (encLenPl pl) := by
  have hself : remapAtomId encLenPairs
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenV1StateJtAtom.id = encLenV1StateJtAtom.id := by
    decide
  have haddr : (encLenPl pl).atomAddr
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenV1StateJtAtom.id =
      pl.atomAddr encLenV1StateJtAtom.id := by
    rw [encLenPl_atomAddr, hself]
  have hsz : encLenV1StateJtAtom.size =
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenV1StateJtAtom.size := rfl
  have hal : encLenV1StateJtAtom.align =
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenV1StateJtAtom.align := rfl
  have hby : encLenV1StateJtAtom.bytes =
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenV1StateJtAtom.bytes := rfl
  unfold RODataAtomLoaded
  refine sepExists_mono fun slice => ?_
  rw [haddr]
  refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left ?_ Entails.rfl
  simp only [dataAtomRealizesSlice, haddr, ← hsz, ← hal, ← hby] at h ⊢
  rw [← dataAtomRealizesBytes_noReloc encLenV1StateJtAtom
    LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encLenV1StateJtAtom pl (encLenPl pl) _ hsz rfl rfl]
  exact h

private theorem cliCtx_to_spqrEncLenCtx {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ LibsignalBinary.Proofs.Spqr.ProtoVarintBase.ProtoEncodedLenCodeCtx (encLenPl pl) := by
  have hsplit : ∀ {A B : SepProp}, (ctx ⊢ A) → (ctx ⊢ B) → (ctx ⊢ A ∗ B) := fun hA hB =>
    Entails.trans (Entails.of_eq (pers_dup ctx)) (AtomSep.sepConj_mono hA hB)
  have hproj : ∀ (a1 a2 : CodeAtom), (CliSpqrSendLoadedCtx pl ⊢ CodeAtomLoaded a1 pl) →
      (hno : noDeadSymRelocs [LibsignalBinary.Proofs.Spqr.Defs.spqrDecodeVarintSlowSym] a1.relocs = true := by decide) →
      (hself : remapAtomId encLenPairs a2.id = a1.id := by decide) →
      (hbytes : a1.bytes = a2.bytes := by rfl) →
      (hrel : a1.relocs = a2.relocs.map (remapReloc encLenPairs) := by decide) →
      (halign : Nat.max a1.align 4 % Nat.max a2.align 4 = 0 := by decide) →
      (hinj : remapTargetInj encLenPairs a2.relocs = true := by decide) →
      ctx ⊢ CodeAtomLoaded a2 (encLenPl pl) := fun a1 a2 hp hno hself hbytes hrel halign hinj =>
    Entails.trans hctx (Entails.trans hp (codeAtomLoaded_encLen a1 a2 pl hno hself hbytes hrel halign hinj))
  unfold LibsignalBinary.Proofs.Spqr.ProtoVarintBase.ProtoEncodedLenCodeCtx
  refine hsplit (hproj encLenChainAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenChainEpochAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenPolyEncoderAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenPolyDecoderAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenKeysUnsampledAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenHeaderSentAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenEkSentAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenEkSentCt1ReceivedAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenNoHeaderReceivedAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenHeaderReceivedAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenCt1SentAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenCt1SentEkReceivedAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenCt2SentAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenChunkedHeaderSentAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenChunkedCt1SampledAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  refine hsplit (hproj encLenV1StateAtom _ (by unfold CliSpqrSendLoadedCtx; sep_cancel)) ?_
  exact Entails.trans hctx (Entails.trans (by unfold CliSpqrSendLoadedCtx; sep_cancel) (roDataAtomLoaded_jt_encLen pl))

private theorem cliPl_to_spqrEncLenPl {pl : LinkPlacement} (hpl : CliSpqrSendPlacement pl) :
    LibsignalBinary.Proofs.Spqr.ProtoVarintBase.ProtoEncodePlacement (encLenPl pl) := by
  have hven : ∀ id off, (encLenPl pl).veneerAt id off = none := fun id off =>
    hpl.no_veneers (remapAtomId encLenPairs id) off
  have hvn : ∀ id offs,
      LibsignalBinary.Proofs.Spqr.ProtoVarintBase.veneersNone (encLenPl pl) id offs = true := by
    intro id offs
    unfold LibsignalBinary.Proofs.Spqr.ProtoVarintBase.veneersNone
    rw [List.all_eq_true]; intro off _; simp [hven]
  have hdec : remapAtomId encLenPairs
      LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowAtom.id =
      LibsignalBinary.Proofs.Spqr.Varint.decodeVarintSlowAtom.id := by decide
  exact
    { sym_decode_varint_slow := by
        simp only [encLenPl, rebindPlAtoms, setSymPl, beq_self_eq_true, ↓reduceIte, hdec]
      ven_varint_slow := hven _ _
      ven_do_reserve_fg := hven _ _
      ven_fg_realloc := hven _ _
      ven_fg_shim := hven _ _
      ven_fg_alloc := hven _ _
      ven_decode_varint := hvn _ _
      ven_encode_varint := hvn _ _
      ven_skip_field := hvn _ _
      ven_bytes_enc_rep := hvn _ _
      ven_bytes_merge := hvn _ _
      ven_enc_len_chain := hven _ _
      ven_enc_len_ch_hdr := hvn _ _
      ven_enc_len_ch_ct1 := hvn _ _
      ven_enc_len_v1 := hvn _ _
      ven_msg_enc_cp := hvn _ _
      ven_msg_enc_auth := hvn _ _
      ven_msg_enc_dec := hvn _ _
      ven_msg_enc_enc := hvn _ _
      ven_msg_enc_dir := hvn _ _
      ven_msg_enc_uc_ekct1 := hvn _ _
      ven_msg_enc_uc_ct1 := hvn _ _
      ven_encode_to_vec := hvn _ _ }

private theorem spqrByteVecSliceOwn_eq :
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecSliceOwn =
      LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecSliceOwn := by
  funext block ptr dq vss
  induction vss generalizing ptr with
  | nil => rfl
  | cons v rest ih =>
    change (LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecOwn block ptr dq v ∗
        LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrByteVecSliceOwn block (ptr + 24#64) dq rest) =
      (LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecOwn block ptr dq v ∗
        LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecSliceOwn block (ptr + 24#64) dq rest)
    rw [ih]; rfl

private theorem chainEpochPBSliceOwn_eq :
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainEpochPBSliceOwn =
      LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBSliceOwn := by
  funext block ptr dq es
  induction es generalizing ptr with
  | nil => rfl
  | cons e rest ih =>
    dsimp only [LibsignalBinary.Proofs.Cli.SpqrSendDefs.ChainEpochPBSliceOwn,
      LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBSliceOwn]
    rw [ih]; rfl

private theorem polyEncoderPBOwn_eq :
    PolynomialEncoderPBOwn = LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PolynomialEncoderPBOwn := by
  funext block ptr dq pb
  simp only [PolynomialEncoderPBOwn, LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PolynomialEncoderPBOwn,
    ProtoPolyEncoderOwn, LibsignalBinary.Proofs.Spqr.Defs.ProtoPolyEncoderOwn,
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrNestedByteVecOwn,
    LibsignalBinary.Proofs.Spqr.Defs.SpqrNestedByteVecOwn, spqrByteVecSliceOwn_eq]

private theorem polyDecoderPBOwn_eq :
    PolynomialDecoderPBOwn = LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PolynomialDecoderPBOwn := by
  funext block ptr dq pb
  simp only [PolynomialDecoderPBOwn, LibsignalBinary.Proofs.Spqr.ProtoPBDefs.PolynomialDecoderPBOwn,
    ProtoPolyDecoderOwn, LibsignalBinary.Proofs.Spqr.Defs.ProtoPolyDecoderOwn,
    LibsignalBinary.Proofs.Cli.SpqrSendDefs.SpqrNestedByteVecOwn,
    LibsignalBinary.Proofs.Spqr.Defs.SpqrNestedByteVecOwn, spqrByteVecSliceOwn_eq]

private theorem optPolyEncoderPBOwn_eq :
    LibsignalBinary.Proofs.Cli.SpqrSendOwn.OptPolyEncoderPBOwn =
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPolyEncoderPBOwn := by
  funext block ptr dq opt
  cases opt <;> simp only [LibsignalBinary.Proofs.Cli.SpqrSendOwn.OptPolyEncoderPBOwn,
    LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPolyEncoderPBOwn, polyEncoderPBOwn_eq]; rfl

private theorem optPolyDecoderPBOwn_eq :
    LibsignalBinary.Proofs.Cli.SpqrSendOwn.OptPolyDecoderPBOwn =
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPolyDecoderPBOwn := by
  funext block ptr dq opt
  cases opt <;> simp only [LibsignalBinary.Proofs.Cli.SpqrSendOwn.OptPolyDecoderPBOwn,
    LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptPolyDecoderPBOwn, polyDecoderPBOwn_eq]; rfl

private theorem chainPBOwn_eq :
    ChainPBOwn = LibsignalBinary.Proofs.Spqr.Defs.ChainPBOwn := by
  funext block ptr dq ch
  simp only [ChainPBOwn, LibsignalBinary.Proofs.Spqr.Defs.ChainPBOwn, chainEpochPBSliceOwn_eq]
  rfl

private theorem chunkedHeaderSentPBOwn_eq :
    ChunkedHeaderSentPBOwn = LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedHeaderSentPBOwn := by
  funext block ptr dq v
  simp only [ChunkedHeaderSentPBOwn, LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedHeaderSentPBOwn,
    optPolyEncoderPBOwn_eq, optPolyDecoderPBOwn_eq]
  rfl

private theorem chunkedCt1SampledPBOwn_eq :
    ChunkedCt1SampledPBOwn = LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt1SampledPBOwn := by
  funext block ptr dq v
  simp only [ChunkedCt1SampledPBOwn, LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt1SampledPBOwn,
    optPolyEncoderPBOwn_eq, optPolyDecoderPBOwn_eq]
  rfl

private theorem v1StatePBOwn_eq :
    V1StatePBOwn = LibsignalBinary.Proofs.Spqr.ProtoPBDefs.V1StatePBOwn := by
  funext block ptr dq pb
  rcases pb with ⟨inner⟩
  cases inner with
  | none => rfl
  | some is =>
    cases is <;> simp only [V1StatePBOwn, LibsignalBinary.Proofs.Spqr.ProtoPBDefs.V1StatePBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedKeysUnsampledPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedKeysUnsampledPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedKeysSampledPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedKeysSampledPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedCt1ReceivedPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt1ReceivedPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedEkSentCt1ReceivedPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedEkSentCt1ReceivedPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedNoHeaderReceivedPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedNoHeaderReceivedPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedHeaderReceivedPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedHeaderReceivedPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedEkReceivedCt1SampledPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedEkReceivedCt1SampledPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedCt1AcknowledgedPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt1AcknowledgedPBOwn,
      LibsignalBinary.Proofs.Cli.SpqrSendOwn.ChunkedCt2SampledPBOwn,
      LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt2SampledPBOwn,
      chunkedHeaderSentPBOwn_eq, chunkedCt1SampledPBOwn_eq,
      optPolyEncoderPBOwn_eq, optPolyDecoderPBOwn_eq] <;> rfl

/-! ## 2. Leaf `PolynomialEncoder`, `PolynomialDecoder`, & 9 `v1_state::unchunked` Contracts -/

theorem enc_len_poly_encoder_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (m : PolynomialEncoder) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenPolyEncoderAtom.id) ctx
      (prostEncodedLenSpec selfPtr (PolynomialEncoderPBOwn block selfPtr dq m) (PolynomialEncoder.encodedLen m) 16) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_poly_encoder_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq m (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenPolyEncoderAtom.id by decide] at h
  rw [polyEncoderPBOwn_eq]; exact h

theorem enc_len_proto_poly_encoder_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (dq : Dfrac) (pb : ProtoPolynomialEncoder) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenPolyEncoderAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ProtoPolyEncoderOwn block selfPtr dq pb)
        (protoPolyEncoderEncodedLen pb) 16) := by
  let m : PolynomialEncoder := { idx := pb.idx, pts := pb.pts, polys := pb.polys }
  have hown : PolynomialEncoderPBOwn block selfPtr dq m = ProtoPolyEncoderOwn block selfPtr dq pb := by
    cases pb; rfl
  have hlen : PolynomialEncoder.encodedLen m = protoPolyEncoderEncodedLen pb :=
    polyEncoder_encodedLen_eq m
  rw [← hown, ← hlen]
  exact enc_len_poly_encoder_ok block selfPtr dq m hctx

theorem enc_len_poly_decoder_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (m : PolynomialDecoder) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenPolyDecoderAtom.id) ctx
      (prostEncodedLenSpec selfPtr (PolynomialDecoderPBOwn block selfPtr dq m) (PolynomialDecoder.encodedLen m) 16) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_poly_decoder_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq m (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenPolyDecoderAtom.id by decide] at h
  rw [polyDecoderPBOwn_eq]; exact h

theorem enc_len_proto_poly_decoder_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (dq : Dfrac) (pb : ProtoPolynomialDecoder) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenPolyDecoderAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ProtoPolyDecoderOwn block selfPtr dq pb)
        (protoPolyDecoderEncodedLen pb) 16) := by
  let m : PolynomialDecoder :=
    { ptsNeeded := pb.ptsNeeded, polys := pb.polys, pts := pb.pts, isComplete := pb.isComplete }
  have hown : PolynomialDecoderPBOwn block selfPtr dq m = ProtoPolyDecoderOwn block selfPtr dq pb := by
    cases pb; rfl
  have hlen : PolynomialDecoder.encodedLen m = protoPolyDecoderEncodedLen pb :=
    polyDecoder_encodedLen_eq m
  rw [← hown, ← hlen]
  exact enc_len_poly_decoder_ok block selfPtr dq m hctx

theorem enc_len_uc_keys_unsampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.KeysUnsampled) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenKeysUnsampledAtom.id) ctx
      (prostEncodedLenSpec selfPtr (UnchunkedKeysUnsampledPBOwn block selfPtr dq m) (V1State.Unchunked.KeysUnsampled.encodedLen m) 16) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_keys_unsampled_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq m (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenKeysUnsampledAtom.id by decide] at h; exact h

theorem enc_len_uc_no_header_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.NoHeaderReceived) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenNoHeaderReceivedAtom.id) ctx
      (prostEncodedLenSpec selfPtr (UnchunkedNoHeaderReceivedPBOwn block selfPtr dq m) (V1State.Unchunked.NoHeaderReceived.encodedLen m) 16) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_no_header_recv_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq m (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenNoHeaderReceivedAtom.id by decide] at h; exact h

theorem enc_len_uc_ct2_sent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.Ct2Sent) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenCt2SentAtom.id) ctx
      (prostEncodedLenSpec selfPtr (UnchunkedCt2SentPBOwn block selfPtr dq m) (V1State.Unchunked.Ct2Sent.encodedLen m) 16) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_ct2_sent_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq m (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenCt2SentAtom.id by decide] at h; exact h

theorem enc_len_uc_ek_sent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.EkSent) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenEkSentAtom.id) ctx
      (prostEncodedLenSpec selfPtr (UnchunkedEkSentPBOwn block selfPtr dq m) (V1State.Unchunked.EkSent.encodedLen m) 16) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_ek_sent_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq m (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenEkSentAtom.id by decide] at h; exact h

theorem enc_len_uc_header_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.HeaderReceived) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenHeaderReceivedAtom.id) ctx
      (prostEncodedLenSpec selfPtr (UnchunkedHeaderReceivedPBOwn block selfPtr dq m) (V1State.Unchunked.HeaderReceived.encodedLen m) 16) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_header_recv_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq m (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenHeaderReceivedAtom.id by decide] at h; exact h

theorem enc_len_uc_header_sent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.HeaderSent) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenHeaderSentAtom.id) ctx
      (prostEncodedLenSpec selfPtr (UnchunkedHeaderSentPBOwn block selfPtr dq m) (V1State.Unchunked.HeaderSent.encodedLen m) 16) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_header_sent_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq m (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenHeaderSentAtom.id by decide] at h; exact h

theorem enc_len_uc_ek_sent_ct1_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.EkSentCt1Received) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenEkSentCt1ReceivedAtom.id) ctx
      (prostEncodedLenSpec selfPtr (UnchunkedEkSentCt1ReceivedPBOwn block selfPtr dq m) (V1State.Unchunked.EkSentCt1Received.encodedLen m) 16) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_ek_sent_ct1_recv_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq m (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenEkSentCt1ReceivedAtom.id by decide] at h; exact h

theorem enc_len_uc_ct1_sent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.Ct1Sent) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenCt1SentAtom.id) ctx
      (prostEncodedLenSpec selfPtr (UnchunkedCt1SentPBOwn block selfPtr dq m) (V1State.Unchunked.Ct1Sent.encodedLen m) 16) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_ct1_sent_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq m (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenCt1SentAtom.id by decide] at h; exact h

theorem enc_len_uc_ct1_sent_ek_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac) (m : V1State.Unchunked.Ct1SentEkReceived) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenCt1SentEkReceivedAtom.id) ctx
      (prostEncodedLenSpec selfPtr (UnchunkedCt1SentEkReceivedPBOwn block selfPtr dq m) (V1State.Unchunked.Ct1SentEkReceived.encodedLen m) 16) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.enc_len_uc_ct1_sent_ek_recv_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq m (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenCt1SentEkReceivedAtom.id by decide] at h; exact h

/-! ## 3. Composite `Epoch`, `Chain`, `Chunked`, & `V1State` Contracts -/

theorem enc_len_epoch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (ep : ChainEpochPB) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChainEpochAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChainEpochPBOwn block selfPtr dq ep)
        (ChainEpochPB.encodedLen ep) 16) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop.enc_len_epoch_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq ep (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenChainEpochAtom.id by decide] at h; exact h

theorem enc_len_chain_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (ch : ChainPB) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChainAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChainPBOwn block selfPtr dq ch)
        (ChainPB.encodedLen ch) 96) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop.enc_len_chain_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq ch
    (cliPl_to_spqrEncLenPl hpl) (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenChainAtom.id by decide] at h
  rw [chainPBOwn_eq]; exact h

theorem enc_len_ch_header_sent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.HeaderSent)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChunkedHeaderSentAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChunkedHeaderSentPBOwn block selfPtr dq v)
        (V1State.Chunked.HeaderSent.encodedLen v) 48) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base.enc_len_ch_header_sent_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq v
    (cliPl_to_spqrEncLenPl hpl) (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenChunkedHeaderSentAtom.id by decide] at h
  rw [chunkedHeaderSentPBOwn_eq]; exact h

theorem enc_len_ch_ct1_sampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.Ct1Sampled)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChunkedCt1SampledAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChunkedCt1SampledPBOwn block selfPtr dq v)
        (V1State.Chunked.Ct1Sampled.encodedLen v) 48) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLenV1Base.enc_len_ch_ct1_sampled_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq v
    (cliPl_to_spqrEncLenPl hpl) (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenChunkedCt1SampledAtom.id by decide] at h
  rw [chunkedCt1SampledPBOwn_eq]; exact h

theorem enc_len_v1_state_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (pb : V1State) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenV1StateAtom.id) ctx
      (prostEncodedLenSpec selfPtr (V1StatePBOwn block selfPtr dq pb)
        (V1State.encodedLen pb) 80) := by
  have h := LibsignalBinary.Proofs.Spqr.ProtoEncodedLen.enc_len_v1_state_ok
    (onExit := onExit) (pl := encLenPl pl) block selfPtr dq pb
    (cliPl_to_spqrEncLenPl hpl) (cliCtx_to_spqrEncLenCtx hctx)
  rw [encLenPl_atomAddr, show remapAtomId encLenPairs _ = encLenV1StateAtom.id by decide] at h
  rw [v1StatePBOwn_eq]; exact h

end LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf
