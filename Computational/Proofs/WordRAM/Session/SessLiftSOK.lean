/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.SokD  -- proof-setup: allow-public-import SOKD, Shp, Sat, Caps, OpHooks, IfHooks, and compSum appear in public signatures
public import Computational.Proofs.WordRAM.Session.AtomicT1  -- proof-setup: allow-public-import DynKit and HioD appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8AstOps  -- proof-setup: allow-public-import sessDynKit and sessPureOpB appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fsChalAnsA and fig8ChalAnsA appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped  -- proof-setup: allow-public-import SessAdvUnliftSimHoles appears in public signatures
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.ReductionDsl.IoCapTables
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# Session `SOKD`, `min`-Gated Blob-Equality Excess, and `SessAdvUnliftSimHoles` Bridge (`Session/SessLiftSOK`)

**Not trusted.** Provides the reusable value-range + site-reach (`SOKD`) and simulation-hole layer
for `atomicSessionOps` reductions lifted via `sessTblL` + `ptStbl` + `reSampR`:

1. **Universal `compQFit`, `sessPrimImpl` / `advDflt` answer bit-length bounds (`≤ 18 * ℓ + 2 ^ 23`),
   `f8_gsuppFiniteAll`, and `sessAdvSimHoles_of_redHolesRB` (§1)**:
   * `compQFit_true`: `compQFit A (fun _ _ => True)` holds unconditionally for every DSL `Comp`.
   * `sessPrimImpl_ans_bits_le` & `sessPrimDefault_ans_bits_le`: every honest `sessPrimImpl` answer
     and every `advDflt` primitive fallback encodes in `≤ 18 * ℓ + 2 ^ 23` bits regardless of query
     length (via `.take` caps on `.aes256CbcEnc` / `.signalMsgEncode`, `Plain ℓ` on `.aes256CbcDec`,
     and `ShortAnsWitness.sessPrimImpl_shortAnsAt` on the remaining 29 `SessOp`s).
   * `f8_gsuppFiniteAll`: `GsuppFiniteAll` on `Fig8G` under `fig8ChalAnsA` (using `.cr`'s
     `∀ k > yps.tcur, yps.vR k = none` normalization).
   * `sessAdvSimHoles_of_redHolesRB`: closes `SessAdvUnliftSimHoles` directly from `RedHolesRB 35`.
2. **Nat-precise & byte-precise `OpHooks` (`sessOpHooks`) and per-tag `IfHooks` (`ofCapAndNat`,
   `sessIfHooksAt`) on `atomicSessionOps` (§2)**:
   * `sessCap := lenCap 768` (`sessCap_sound` via `MacroWordAtomic.atomicLeafIO`).
   * `sessOpHooks`: overrides nat-producing pure ops (`.pbytesLen`, `.bytesLen`, `.finVal`,
     `.u8ToNat`, `.pu32ToNat`, `.u32ToNat`, `.u64ToNat` `↦ 2 ^ 64 - 1`) and byte/wire pure ops
     (including `min`-bounded `.bytesTake`/`.pbytesTake`, `.plainToBytes`, `.wrapWhisperWire`,
     `.wrapPreKeyWire`, `.splitWhisperWire`, and `.signalMsgParse`).
   * `ofCapAndNat` & `sessIfHooksAt`: shapes primitive and challenger answers directly from their
     exact bit-length ceiling (`capPrim` or per-tag `capTag g₀`) and `.nat` ceiling `capNat`, with
     zero `2 ^ B` blowup on `.nat`.
3. **`min`-gated `.bytesEq`/`.pbytesEq` call excess (`sessCallExc`, `sessGateHooks`) and `dynX`
   bounds (`dynX_sess_le_of_sokd`, `dynX_bind_le`) (§3)**:
   * Because `CompMFTable.compSz` charges `min x.length y.length / w + 1` on `.bytesEq` and
     `.pbytesEq`, `sessCallExc` takes `min` of the two operands' byte-length excesses, so loop
     predicates comparing a stored ciphertext (`≤ L_loop` bytes, `n`-independent) against an
     incoming wire ciphertext (`≤ O(n)` bytes) have **zero excess at `L_loop`**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessage aesCbcEncrypt)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (ckaAnsBudget prngAnsBudget sessPrimAnsBudget)
open CryptoVerification.E2E.RAM (CkaG Fig8G FsG PrngG SessPrimArgs advDflt advWire)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRangeCodec RAMMacros
  RAMSnapshot ansBudgetSum natToBits)
open ReductionDsl (AtomicPureOp AtomicSort Comp CostedReduction Env Expr FSAEADTag GameCodec Iface
  Ops SMTag Sig SigIoCapSound Ty atomicPureOps atomicSessionOps atomicSig atomicSig_ioCapSound
  binStIo_le bits fig8SmIface fig8StOfV fsaeadHeaderIface ghostStIo_le)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod sessPrimImpl sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec lawfulBitCodec_list
  lawfulBitCodec_nat lawfulBitCodec_option lawfulBitCodec_prod lawfulBitCodec_sum
  lawfulBitCodec_unit lawfulBitCodec_vector)
open Computational.Proofs.ReductionDsl.AtomicSizeHonest (pbVarint_length_le_bits)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (cka_shortAnsAt_all encode_bitvec_len
  encode_bool_len encode_bv8_list_len encode_option_len_le encode_option_none_len encode_plain_len
  encode_prod_len prng_shortAnsAt_all sessPrimImpl_shortAnsAt shortAnsAt_sessPrimSigma_iff
  shortAnsAt_singleOracleSigma_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedHolesRB compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (atomicLeafIO pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat IfHooks OpHooks Sat Shp
  aExpr aExpr_sound)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (CapSound fitB genOpHooks genOpHooks_sound
  lenCap lenCap_sound ofB overrideHooks override_sound)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encodeList_const_length)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (CallLe Ty.LeafLe bigW bits_mono
  dynX_le_compSum_opCharge ioW_le_opCapL opCapL)
open Computational.Proofs.WordRAM.Form1.ByteRange (RX aExpr_calls)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fsG_sigma
  lawful_libsignalMsgPublicPart lawful_party lawful_sessCod lawful_via)
open Computational.Proofs.WordRAM.Form1.SokD (SOKD)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc pb_encode_length)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (layNoNatTag length_lt_layEncList
  mem_layEnc_le_layEncList)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (gsuppFiniteAll_of_injOn_sessWireAnsA
  gsuppFiniteAll_of_lawfulSigma_sessWireAnsA sessDynKit sessOps_sizeHonest
  sessReSampI_sampSizeHonest)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (encode_nat_length_eq fig8ChalAnsA
  fig8ChalAnsA_at fsChalAnsA fsChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (SessRedParams liftSessBaseRed
  reSampEC sessBaseIface sessBaseWireBij sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fsG_sigma_split primAddAnsBits sessPureOpSz
  sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)

namespace Computational.Proofs.WordRAM.Session.SessLiftSOK

/-! ## §1. Universal `compQFit`, `sessPrimImpl` / `advDflt` Bounds, `GsuppFiniteAll`, & Sim Bridge -/

section SimBridge

/-- `compQFit A (fun _ _ => True)` holds unconditionally for every DSL computation `cm` and
environment `ρ`. -/
theorem compQFit_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      compQFit A (fun _ _ => True) cm ρ
  | _, _, .ret _, _ => trivial
  | _, _, .sample _ _, _ => trivial
  | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, ρ =>
      ⟨compQFit_true A c ρ, fun x _ => compQFit_true A k (.cons x ρ)⟩
  | _, _, .ite b c d, ρ => by
      dsimp only [compQFit]
      split
      · exact compQFit_true A c ρ
      · exact compQFit_true A d ρ
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [compQFit]
      cases e.eval ρ with
      | none => exact compQFit_true A n ρ
      | some x => exact compQFit_true A s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      dsimp only [compQFit]
      cases e.eval ρ with
      | inl x => exact compQFit_true A l (.cons x ρ)
      | inr y => exact compQFit_true A r (.cons y ρ)
  | _, _, .iter _ _ body, ρ => fun _ _ a _ => compQFit_true A body (.cons a ρ)
  | _, _, .findM _ _ p, ρ => fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .anyM _ _ p, ρ => fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .mapM _ _ p, ρ => fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, ρ => fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .foldM _ _ _ f, ρ => fun _ _ x _ acc _ => compQFit_true A f (.cons x (.cons acc ρ))

/-- **Universal `18 * ℓ + 2 ^ 23` bit-length bound on `sessPrimImpl` answers** across all 32
`SessOp`s (independent of query length). -/
theorem sessPrimImpl_ans_bits_le (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q : SessPrimQuery ℓ Pt) (a : (sessPrimSpec ℓ Pt).Range q)
    (ha : a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q)) :
    ((instBitCodecSessCod ℓ Pt q.1).encode a).length ≤ 18 * ℓ + 2 ^ 23 := by
  have hshort := sessPrimImpl_shortAnsAt ℓ Pt hPt C K Dh encPt encT decT lam q a ha
  rw [shortAnsAt_sessPrimSigma_iff] at hshort
  rcases q with ⟨o, x⟩
  rcases o with o | o | o | ⟨⟩ | ⟨⟩ | o | ⟨⟩
  · cases o with
    | aes256CbcEnc =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha
        subst ha
        obtain ⟨k, iv, pt⟩ := x
        change (BitCodec.encode ((aesCbcEncrypt C.E k iv pt.toList).take
          (32 * (ℓ / 32 + 2)))).length ≤ 18 * ℓ + 2 ^ 23
        rw [encode_bv8_list_len]
        have htake := List.length_take_le (32 * (ℓ / 32 + 2)) (aesCbcEncrypt C.E k iv pt.toList)
        have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
        omega
    | aes256CbcDec =>
        change (BitCodec.encode (a : Option (Plain ℓ))).length ≤ 18 * ℓ + 2 ^ 23
        refine (encode_option_len_le a (8 * ℓ) fun p _ => ?_).trans (by omega)
        rw [encode_plain_len]
    | signalMsgEncode =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha
        subst ha
        obtain ⟨⟨msgVer, rk, ctr, prevCtr⟩, ct, pqMsg, addr?, idS, idR, macKey⟩ := x
        change (BitCodec.encode ((SignalMessage.new C.F protoSignalCodec msgVer macKey addr? rk ctr
          prevCtr ct idS idR pqMsg).serialized.take (32 * (2 * (ℓ / 32) + 24)))).length ≤
            18 * ℓ + 2 ^ 23
        rw [encode_bv8_list_len]
        have htake := List.length_take_le (32 * (2 * (ℓ / 32) + 24))
          (SignalMessage.new C.F protoSignalCodec msgVer macKey addr? rk ctr prevCtr ct idS idR
            pqMsg).serialized
        have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
        omega
    | sessionKeyPairGen | sessionRootCreateChain | chainStep | deriveMsgKeys
    | signalMsgVerifyMac | hmacSha256Op _ | aes256EncBlock | aes256DecBlock =>
        dsimp only [sessPrimAnsBudget] at hshort
        omega
  · cases o <;>
      { dsimp only [sessPrimAnsBudget] at hshort; omega }
  · cases o <;>
      { dsimp only [sessPrimAnsBudget] at hshort; omega }
  · dsimp only [sessPrimAnsBudget] at hshort; omega
  · dsimp only [sessPrimAnsBudget] at hshort; omega
  · cases o <;>
      { dsimp only [sessPrimAnsBudget] at hshort; omega }
  · dsimp only [sessPrimAnsBudget] at hshort; omega

/-- Every `default` fallback value of `instBitCodecSessCod ℓ Pt o` encodes in `≤ 1024` bits when
`Pt` encodes in `≤ 512` bits. -/
theorem sessPrimDefault_ans_bits_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (o : SessOp) :
    ((instBitCodecSessCod ℓ Pt o).encode default).length ≤ 1024 := by
  cases o with
  | sym o =>
      cases o with
      | sessionKeyPairGen =>
          change (BitCodec.encode (default : PublicKey × BitVec 256)).length ≤ 1024
          rw [encode_prod_len, pk_len, encode_bitvec_len]; decide
      | sessionRootCreateChain =>
          change (BitCodec.encode (none : Option (BitVec 256 × BitVec 256))).length ≤ 1024
          rw [encode_option_none_len]; decide
      | chainStep =>
          change (BitCodec.encode (none : Option ((BitVec 256 × BitVec 32) × BitVec 256))).length ≤
            1024
          rw [encode_option_none_len]; decide
      | deriveMsgKeys =>
          change (BitCodec.encode
            (default : BitVec 256 × BitVec 256 × BitVec 128 × BitVec 32)).length ≤ 1024
          rw [encode_prod_len, encode_prod_len, encode_prod_len,
            encode_bitvec_len, encode_bitvec_len, encode_bitvec_len, encode_bitvec_len]
          decide
      | aes256CbcEnc | signalMsgEncode =>
          change (BitCodec.encode ([] : Bytes)).length ≤ 1024
          rw [encode_bv8_list_len]; decide
      | aes256CbcDec =>
          change (BitCodec.encode (none : Option (Plain ℓ))).length ≤ 1024
          rw [encode_option_none_len]; decide
      | signalMsgVerifyMac =>
          change (BitCodec.encode false).length ≤ 1024
          rw [encode_bool_len]; decide
      | hmacSha256Op _ | aes256EncBlock | aes256DecBlock =>
          change (BitCodec.encode (default : BitVec _)).length ≤ 1024
          rw [encode_bitvec_len]; decide
  | grp o =>
      cases o with
      | ptBase | ptLam | ptDh => exact (hPt default).trans (by decide)
      | ptIsZero | ptEq =>
          change (BitCodec.encode false).length ≤ 1024
          rw [encode_bool_len]; decide
      | ptEncBytes =>
          change (BitCodec.encode ([] : Bytes)).length ≤ 1024
          rw [encode_bv8_list_len]; decide
      | extractPrfTag =>
          change (BitCodec.encode (default : BitVec 256)).length ≤ 1024
          rw [encode_bitvec_len]; decide
      | rootExpandPrg =>
          change (BitCodec.encode (default : BitVec 256 × BitVec 256)).length ≤ 1024
          rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]; decide
  | spqr o =>
      cases o with
      | spqrV1InitOp =>
          change (BitCodec.encode ([] : Bytes)).length ≤ 1024
          rw [encode_bv8_list_len]; decide
      | spqrNegotiateInit =>
          change (BitCodec.encode (false, (none : Option (Option Bytes)))).length ≤ 1024
          rw [encode_prod_len, encode_bool_len, encode_option_none_len]; decide
      | spqrBraidSend =>
          change (BitCodec.encode
            (false, (none : Option (Bytes × BitVec 64 × Option (BitVec 64 × BitVec 256) × Bytes)))).length ≤ 1024
          rw [encode_prod_len, encode_bool_len, encode_option_none_len]; decide
      | spqrBraidRecv =>
          change ([false, false, false] : List Bool).length ≤ 1024
          decide
      | spqrChainFromVn =>
          change (BitCodec.encode (none : Option ReductionDsl.SpqrChainV)).length ≤ 1024
          rw [encode_option_none_len]; decide
      | spqrChainAddEpoch =>
          change (BitCodec.encode (false, (none : Option ReductionDsl.SpqrChainV))).length ≤ 1024
          rw [encode_prod_len, encode_bool_len, encode_option_none_len]; decide
      | spqrChainNextKey =>
          change (BitCodec.encode
            (false, (none : Option (Bytes × BitVec 32 × BitVec 256)))).length ≤ 1024
          rw [encode_prod_len, encode_bool_len, encode_option_none_len]; decide
      | kem768FromSeed =>
          change (BitCodec.encode (([] : Bytes), ([] : Bytes), ([] : Bytes))).length ≤ 1024
          rw [encode_prod_len, encode_prod_len]
          dsimp only
          rw [encode_bv8_list_len]; decide
      | kem768Encaps1 =>
          change (BitCodec.encode (none : Option (Bytes × Bytes × BitVec 256))).length ≤ 1024
          rw [encode_option_none_len]; decide
      | kem768Encaps2 =>
          change (BitCodec.encode (none : Option Bytes)).length ≤ 1024
          rw [encode_option_none_len]; decide
      | kem768Decaps =>
          change (BitCodec.encode (none : Option (BitVec 256))).length ≤ 1024
          rw [encode_option_none_len]; decide
      | kem768ValidPk =>
          change (BitCodec.encode false).length ≤ 1024
          rw [encode_bool_len]; decide
  | ptEnc =>
      change (BitCodec.encode (default : PublicKey)).length ≤ 1024
      rw [pk_len]; decide
  | ptDec =>
      change (BitCodec.encode (none : Option Pt)).length ≤ 1024
      rw [encode_option_none_len]; decide
  | curve o =>
      cases o <;>
        { change (BitCodec.encode false).length ≤ 1024
          rw [encode_bool_len]; decide }
  | samplePt => exact (hPt default).trans (by decide)

/-- Every `(CkaG Pt).Range q` value encodes in `≤ 2 ^ 17` bits under `OracleRangeCodec`. -/
theorem cka_range_bits_le {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (q : (CkaG Pt).Domain) (y : (CkaG Pt).Range q) :
    ((OracleRangeCodec.codec (G := CkaG Pt) q).encode y).length ≤ 2 ^ 17 := by
  have h := cka_shortAnsAt_all hPt q y
  have hcEq : (ckaAnsBudget (Pt := Pt)) =
      ansBudgetSum (ansBudgetSum (ansBudgetSum
        (ansBudgetSum (fun _ => 2 ^ 17) (fun _ => 2 ^ 17))
        (fun _ => 2 ^ 17)) (fun _ => 2 ^ 17)) (fun _ => 2 ^ 17) := by
    funext x; rcases x with (((x | x) | x) | x) | x <;> rfl
  rw [hcEq] at h
  rcases q with (((q | q) | q) | q) | q
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_sum_inl_iff, shortAnsAt_singleOracleSigma_iff] at h
    exact h
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff] at h
    exact h
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff,
      shortAnsAt_singleOracleSigma_iff] at h
    exact h
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff] at h
    exact h
  · rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff] at h
    exact h

/-- Every `(PrngG Pt).Range q` value encodes in `≤ 2 ^ 17` bits under `OracleRangeCodec`. -/
theorem prng_range_bits_le {Pt : Type} [BitCodec Pt]
    (q : (PrngG Pt).Domain) (y : (PrngG Pt).Range q) :
    ((OracleRangeCodec.codec (G := PrngG Pt) q).encode y).length ≤ 2 ^ 17 := by
  have h := prng_shortAnsAt_all q y
  have hpEq : (prngAnsBudget (Pt := Pt)) =
      ansBudgetSum (ansBudgetSum
        (ansBudgetSum (fun _ => 2 ^ 17) (fun _ => 2 ^ 17))
        (fun _ => 2 ^ 17)) (fun _ => 2 ^ 17) := by
    funext x; rcases x with ((x | x) | x) | x <;> rfl
  rw [hpEq] at h
  rcases q with ((q | q) | q) | q
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_singleOracleSigma_iff] at h
    exact h
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff,
      shortAnsAt_singleOracleSigma_iff] at h
    exact h
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff] at h
    exact h
  · rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff] at h
    exact h

/-- Default challenger answer `default : (FsG Pt ℓ).Range _` satisfies `fsChalAnsA` for `1 ≤ cap`. -/
theorem fsDefault_chalAns {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hcap : 1 ≤ cap) (g₀ : FSAEADTag)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) :
    fsChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w cap capNat (.inr (.inr g₀)) x
      ((fsaeadHeaderWireBij ℓ Pt).ansBack g₀ x default) := by
  have hfb : (fsaeadHeaderWireBij ℓ Pt).ansFwd g₀ x
      ((fsaeadHeaderWireBij ℓ Pt).ansBack g₀ x default) = default :=
    (fsaeadHeaderWireBij ℓ Pt).fwd_back g₀ x default
  cases g₀ <;>
    { refine ⟨?_, trivial, trivial⟩
      change ((OracleRangeCodec.codec (G := FsG Pt ℓ) _).encode
        ((fsaeadHeaderWireBij ℓ Pt).ansFwd _ x
          ((fsaeadHeaderWireBij ℓ Pt).ansBack _ x default))).length ≤ cap
      rw [hfb]
      change ([false] : List Bool).length ≤ cap
      exact hcap }

/-- Default challenger answer `default : (Fig8G Pt ℓ).Range _` satisfies `fig8ChalAnsA` (`1 ≤ cap`). -/
theorem f8Default_chalAns {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hcap : 1 ≤ cap) (g₀ : SMTag)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    fig8ChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w cap capNat (.inr (.inr g₀)) x
      ((fig8SmWireBij ℓ Pt).ansBack g₀ x default) := by
  have hfb : (fig8SmWireBij ℓ Pt).ansFwd g₀ x
      ((fig8SmWireBij ℓ Pt).ansBack g₀ x default) = default :=
    (fig8SmWireBij ℓ Pt).fwd_back g₀ x default
  have hlen : sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) cap (.inr (.inr g₀)) x
      ((fig8SmWireBij ℓ Pt).ansBack g₀ x default) := by
    change ((OracleRangeCodec.codec (G := Fig8G Pt ℓ) _).encode
      ((fig8SmWireBij ℓ Pt).ansFwd g₀ x
        ((fig8SmWireBij ℓ Pt).ansBack g₀ x default))).length ≤ cap
    rw [hfb]
    cases g₀ <;> exact hcap
  cases g₀ with
  | tr | ch | dl | ij => exact ⟨hlen, trivial, trivial⟩
  | cr =>
      refine ⟨hlen, trivial, trivial, fun yps hyps => ?_⟩
      rw [hfb] at hyps
      cases hyps

theorem fsDefault_chalAns_at {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {capTag : FSAEADTag → ℕ} (g₀ : FSAEADTag) (hcap : 1 ≤ capTag g₀)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) :
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat (.inr (.inr g₀)) x
      ((fsaeadHeaderWireBij ℓ Pt).ansBack g₀ x default) :=
  fsDefault_chalAns hcap g₀ x

theorem f8Default_chalAns_at {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    {capTag : SMTag → ℕ} (g₀ : SMTag) (hcap : 1 ≤ capTag g₀)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat (.inr (.inr g₀)) x
      ((fig8SmWireBij ℓ Pt).ansBack g₀ x default) := by
  have h := f8Default_chalAns (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (w := w) (capNat := capNat) hcap g₀ x
  cases g₀ <;> exact h

private theorem encode_inj_of_lawful {α : Type} [BitCodec α] (hL : LawfulBitCodec α) :
    Function.Injective (BitCodec.encode (α := α)) := fun a₁ a₂ heq => by
  have h1 := hL a₁ []
  have h2 := hL a₂ []
  rw [List.append_nil] at h1 h2
  rw [heq, h2] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

private def psToTuple {Γ T Sig SS RS : Type} :
    CryptoGames.SM.Construction.PartyState Γ T Sig SS RS →
      CryptoGames.Party × Sig × Option SS × List (Option RS) × Γ × Option T × ℕ
  | ⟨p, rk, vS, vR, γ, cur, tc⟩ => (p, rk, vS, (List.range (tc + 1)).map vR, γ, cur, tc)

private theorem partyState_encode_injOn {Γ T Sig SS RS : Type} [BitCodec Γ] [BitCodec T]
    [BitCodec Sig] [BitCodec SS] [BitCodec RS]
    (hΓ : LawfulBitCodec Γ) (hT : LawfulBitCodec T) (hSig : LawfulBitCodec Sig)
    (hSS : LawfulBitCodec SS) (hRS : LawfulBitCodec RS)
    {s₁ s₂ : CryptoGames.SM.Construction.PartyState Γ T Sig SS RS}
    (hv₁ : ∀ k > s₁.tcur, s₁.vR k = none) (hv₂ : ∀ k > s₂.tcur, s₂.vR k = none)
    (heq : BitCodec.encode s₁ = BitCodec.encode s₂) : s₁ = s₂ := by
  have hL : LawfulBitCodec (CryptoGames.Party × Sig × Option SS × List (Option RS) × Γ ×
      Option T × ℕ) :=
    lawfulBitCodec_prod lawful_party (lawfulBitCodec_prod hSig
      (lawfulBitCodec_prod (lawfulBitCodec_option hSS)
        (lawfulBitCodec_prod (lawfulBitCodec_list (lawfulBitCodec_option hRS))
          (lawfulBitCodec_prod hΓ
            (lawfulBitCodec_prod (lawfulBitCodec_option hT) lawfulBitCodec_nat)))))
  cases s₁ with
  | mk p₁ rk₁ vS₁ vR₁ γ₁ cur₁ tc₁ =>
  cases s₂ with
  | mk p₂ rk₂ vS₂ vR₂ γ₂ cur₂ tc₂ =>
  change BitCodec.encode (psToTuple ⟨p₁, rk₁, vS₁, vR₁, γ₁, cur₁, tc₁⟩) =
    BitCodec.encode (psToTuple ⟨p₂, rk₂, vS₂, vR₂, γ₂, cur₂, tc₂⟩) at heq
  have hTup : psToTuple ⟨p₁, rk₁, vS₁, vR₁, γ₁, cur₁, tc₁⟩ =
      psToTuple ⟨p₂, rk₂, vS₂, vR₂, γ₂, cur₂, tc₂⟩ :=
    encode_inj_of_lawful hL heq
  dsimp only [psToTuple] at hTup hv₁ hv₂
  injection hTup with hp hrest
  injection hrest with hrk hrest
  injection hrest with hvS hrest
  injection hrest with hmap hrest
  injection hrest with hγ hrest
  injection hrest with hcur htc
  subst hp hrk hvS hγ hcur htc
  congr 1
  funext k
  by_cases hk : k ≤ tc₁
  · have hlt : k < ((List.range (tc₁ + 1)).map vR₁).length := by simp; omega
    have hg := congrArg (fun l : List (Option RS) => l[k]?) hmap
    simpa [List.getElem?_range (show k < tc₁ + 1 by omega)] using hg
  · rw [hv₁ k (by omega), hv₂ k (by omega)]

private theorem sessBase_toQ_inl_is_prim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g₁ : _) (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)).denote) :
    ∃ pq : SessPrimQuery ℓ Pt,
      (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inl g₁) x' = .inl pq := by
  rcases g₁ with ⟨((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o), h⟩
  · exact nomatch h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem sessBase_toQ_smp_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g₂ : _)
    (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inr (.inl g₂))).denote) :
    (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inr (.inl g₂)) x' =
      .inl ⟨.samplePt, ()⟩ := by
  rcases g₂ with ⟨(_ | _ | (_ | _ | _ | _)), h⟩
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · rfl

/-- Closed `GsuppFiniteAll` on `reSampI (sessBaseIface … (fig8SmIface ℓ Pt)) f` for any `A`
implying `sessWireAnsA (fig8SmWireBij ℓ Pt) capMax` and `vR`-support truncation on `.cr`
(covers both uniform `fig8ChalAnsA` and per-tag `fig8ChalAnsA_at`). -/
theorem f8_gsuppFiniteAll_of_wire_cr {ℓ capMax : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (f : SampFn (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    {A : AnsPred (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
    (hWire : ∀ g x y, A g x y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (fig8SmWireBij ℓ Pt) capMax g x y)
    (hCr : ∀ x y s, A (.inr (.inr .cr)) x y →
      (fig8SmWireBij ℓ Pt).ansFwd .cr x y = some s → ∀ k > s.tcur, s.vR k = none) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f)
      A := by
  refine gsuppFiniteAll_of_injOn_sessWireAnsA (fig8SmWireBij ℓ Pt) f hWire ?_
  intro g x B y₁ hy₁ y₂ hy₂ heq
  dsimp only at heq
  have hPrimInj : ∀ (q : (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)
      (pq : SessPrimQuery ℓ Pt), q = .inl pq →
      Function.Injective (primAddAnsBits (ℓ := ℓ) (Pt := Pt) q) := by
    rintro _ pq rfl a₁ a₂ h
    exact encode_inj_of_lawful (lawful_sessCod ℓ Pt hLawfulPt pq.1) h
  have hb₁ := B.back_fwd g x y₁
  have hb₂ := B.back_fwd g x y₂
  suffices hfwd : B.ansFwd g x y₁ = B.ansFwd g x y₂ by
    rw [← hb₁, ← hb₂, hfwd]
  rcases g with o | (s | g₀)
  · obtain ⟨pq, hpq⟩ := sessBase_toQ_inl_is_prim (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) o x
    exact hPrimInj (B.toQ (.inl o) x) pq hpq heq
  · exact hPrimInj (B.toQ (.inr (.inl s)) x) ⟨.samplePt, ()⟩
      (sessBase_toQ_smp_eq (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) s x) heq
  · have hFig8C : LawfulBitCodec (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt) :=
      lawfulBitCodec_prod
        (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_option hLawfulPt))
        (lawfulBitCodec_prod lawfulBitCodec_nat
          (lawfulBitCodec_prod
            (lawfulBitCodec_prod (lawfulBitCodec_list (lawfulBitCodec_bitVec 8))
              (lawfulBitCodec_bitVec 64))
            (lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8))))
    have hSmRr : LawfulBitCodec
        (CryptoGames.SM.RecvResult (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ)) :=
      lawful_via
        (lawfulBitCodec_option
          (lawfulBitCodec_prod lawfulBitCodec_nat
            (lawfulBitCodec_prod lawfulBitCodec_nat
              (lawfulBitCodec_option
                (lawfulBitCodec_prod lawful_libsignalMsgPublicPart
                  (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8)))))))
        (fun x => by cases x <;> rfl)
    have hCkaSt : LawfulBitCodec (CryptoGames.CKA.DDH.State (BitVec 256) Pt) :=
      lawful_via (lawfulBitCodec_sum hLawfulPt (lawfulBitCodec_bitVec 256))
        (fun x => by cases x <;> rfl)
    have hFsSend : LawfulBitCodec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)) := by
      delta MainSecurity.instBitCodecRatchetSenderState
      exact lawful_via (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) lawfulBitCodec_nat)
        (fun _ => rfl)
    have hFsRecv : LawfulBitCodec (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) := by
      delta MainSecurity.instBitCodecRatchetReceiverState
      exact lawful_via
        (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256)
          (lawfulBitCodec_prod lawfulBitCodec_nat
            (lawfulBitCodec_list
              (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_bitVec 256)))))
        (fun _ => rfl)
    cases g₀ with
    | tr | ch =>
        exact encode_inj_of_lawful (lawfulBitCodec_option hFig8C) heq
    | dl | ij =>
        exact encode_inj_of_lawful (lawfulBitCodec_option hSmRr) heq
    | cr =>
        change BitCodec.encode (Option.map (fig8StOfV (ℓ := ℓ) (Pt := Pt)) y₁) =
          BitCodec.encode (Option.map (fig8StOfV (ℓ := ℓ) (Pt := Pt)) y₂) at heq
        cases y₁ with
        | none =>
            cases y₂ with
            | none => rfl
            | some v₂ => cases heq
        | some v₁ =>
            cases y₂ with
            | none => cases heq
            | some v₂ =>
                change true :: BitCodec.encode (fig8StOfV (ℓ := ℓ) (Pt := Pt) v₁) =
                  true :: BitCodec.encode (fig8StOfV (ℓ := ℓ) (Pt := Pt) v₂) at heq
                injection heq with _ hs
                exact congrArg some (partyState_encode_injOn hCkaSt hLawfulPt
                  (lawfulBitCodec_bitVec 256) hFsSend hFsRecv
                  (hCr x (some v₁) _ hy₁ rfl) (hCr x (some v₂) _ hy₂ rfl) hs)

/-- Closed `GsuppFiniteAll` on `reSampI (sessBaseIface … (fig8SmIface ℓ Pt)) f` for any `A`
implying `fig8ChalAnsA w cap capNat`. -/
theorem f8_gsuppFiniteAll {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (f : SampFn (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    {A : AnsPred (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
    (hImp : ∀ g x y, A g x y →
      fig8ChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat g x y) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f)
      A :=
  f8_gsuppFiniteAll_of_wire_cr (capMax := cap) hLawfulPt f
    (fun g x y hy => by
      have h := hImp g x y hy
      rcases g with o | (s | g₀)
      · exact h
      · exact h
      · cases g₀ <;> exact h.1)
    (fun x y s hy ha => (hImp (.inr (.inr .cr)) x y hy).2.2.2 s ha)

/-- Closed `GsuppFiniteAll` on `FsG Pt ℓ` for `fsChalAnsA_at w capPrim capTag capNat`. -/
theorem fs_gsuppFiniteAll_at {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capTag : FSAEADTag → ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))) :
    GsuppFiniteAll
      (reSampI
        (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f)
      (fsChalAnsA_at w capPrim capTag capNat) :=
  let capMax := max capPrim (max (capTag .tr) (max (capTag .ch)
    (max (capTag .cs) (max (capTag .cr) (max (capTag .dl) (capTag .ij))))))
  gsuppFiniteAll_of_lawfulSigma_sessWireAnsA (cap := capMax)
    (A := fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim capTag capNat)
    hLawfulPt (lawful_fsG_sigma Pt ℓ hLawfulPt) fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) f
    fun g x y hy => by
      rcases g with o | (s | g₀)
      · exact le_trans hy (le_max_left _ _)
      · exact le_trans hy (le_max_left _ _)
      · have hlen : sessWireAnsA (fsaeadHeaderWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y :=
          hy.1
        dsimp only [sessWireAnsA] at hlen ⊢
        cases g₀ <;> dsimp only [capMax] <;> omega

/-- Closed `GsuppFiniteAll` on `Fig8G Pt ℓ` for `fig8ChalAnsA_at w capPrim capTag capNat`. -/
theorem f8_gsuppFiniteAll_at {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capTag : SMTag → ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f)
      (fig8ChalAnsA_at w capPrim capTag capNat) :=
  let capMax := max capPrim (max (capTag .tr) (max (capTag .ch)
    (max (capTag .dl) (max (capTag .ij) (capTag .cr)))))
  f8_gsuppFiniteAll_of_wire_cr (capMax := capMax)
    (A := fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim capTag capNat)
    hLawfulPt f
    (fun g x y hy => by
      rcases g with o | (s | g₀)
      · exact le_trans hy (le_max_left _ _)
      · exact le_trans hy (le_max_left _ _)
      · have hlen : sessWireAnsA (fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y := by
          cases g₀ <;> exact hy.1
        dsimp only [sessWireAnsA] at hlen ⊢
        cases g₀ <;> dsimp only [capMax] <;> omega)
    (fun _ _ s hy ha => hy.2.2.2 s ha)

private theorem sessBase_apply_wire {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g' : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g').denote)
    {P_ans : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g').denote → Prop}
    {F : (i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain) →
      (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → Prop}
    (h : ∀ u : (sessPrimSpec ℓ Pt + W).Range
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g' x'),
      F (.inr ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g' x')) u →
      P_ans ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansBack g' x' u)) :
    ∀ u : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range
        ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc g' x'),
      F ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc g' x') u →
      P_ans ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec g' x' u) := by
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
  change ∀ u : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range (J.enc g' x'),
    F (J.enc g' x') u → P_ans (J.dec g' x' u)
  have hi : J.enc g' x' = .inr (B.toQ g' x') := B.enc_eq g' x'
  have hdec : HEq (J.dec g' x') (B.ansBack g' x') := B.dec_heq g' x'
  revert hdec
  generalize J.dec g' x' = dec
  revert dec
  generalize J.enc g' x' = i at hi ⊢
  subst hi
  intro dec hdec
  rw [eq_of_heq hdec]
  exact h

/-- **Universal `SessAdvUnliftSimHoles` constructor from `RedHolesRB 35`** using `Q := fun _ _ => True`
and `compQFit_true`. -/
theorem sessAdvSimHoles_of_redHolesRB {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (hI : WireBij W I) (g : GameWireCodec G)
    {w qF : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I) (hpB : p.B = 35)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool)
    (Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Q_in : G.Domain → Prop)
    (InvN : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach : ℕ → R.σ.denote → Prop)
    (hRB :
      let hw0 : 0 < w := by omega
      let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      @RedHolesRB _ _ _ _ (reSampI J f) _ _ _ _ _ _ _
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec
        p.B w RAMMacros.none (aEnc ℓ Pt) Ans Q_in p.E (reSampEC f p.EC)
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) p.rc
        ((advWire ℓ Pt W g () ()).withBridge (wireBridgeT (reSampI J f)))
        InvN Reach () qF)
    (hPrimA : ∀ g' x' y,
      (∀ g₀, g' ≠ .inr (.inr g₀)) →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (18 * ℓ + 2 ^ 23) g' x' y →
      Ans g' x' y)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hChDflt : ∀ g₀ x',
      Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (hAdv : ∀ X, AdvOK X →
      IsQueryBoundP X (fun q => q.isRight = true) qF ∧ AllGameQueries Q_in X) :
    SessAdvUnliftSimHoles WFit hI g w qF AdvOK p R where
  hw0 := by omega
  hB28 := by omega
  hw := by omega
  holes := by
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    refine ⟨aEnc ℓ Pt, Ans, Q_in, fun _ _ => True, InvN, Reach, hRB,
      compQFit_true (I := reSampI J f) Ans R_re.init (.cons () .nil),
      fun _ t s _ _ _ =>
        compQFit_true (I := reSampI J f) Ans R_re.handle (.cons s (.cons (Cd.qenc t) .nil)),
      fun _ s b _ _ =>
        compQFit_true (I := reSampI J f) Ans R_re.finish (.cons s (.cons b .nil)),
      ?_, ?_, ?_, ?_, hAdv⟩
    · intro g' x' _
      refine sessBase_apply_wire hI g' x' (F := fun i u => u = advDflt ℓ Pt W i)
        (fun u hu => ?_) (advDflt ℓ Pt W (J.enc g' x')) rfl
      rcases g' with g₁ | (g₂ | g₀)
      · obtain ⟨pq, hpq⟩ := sessBase_toQ_inl_is_prim (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hI g₁ x'
        have hpq' : B.toQ (.inl g₁) x' = .inl pq := hpq
        refine hPrimA (.inl g₁) x' _ (by intro _ h; cases h) ?_
        have hfb := B.fwd_back (.inl g₁) x' u
        change (primAddAnsBits (B.toQ (.inl g₁) x')
          (B.ansFwd (.inl g₁) x' (B.ansBack (.inl g₁) x' u))).length ≤ 18 * ℓ + 2 ^ 23
        rw [hfb]
        clear hfb
        revert u hu
        change ∀ u : (sessPrimSpec ℓ Pt + W).Range (B.toQ (.inl g₁) x'),
          u = advDflt ℓ Pt W (.inr (B.toQ (.inl g₁) x')) →
          (primAddAnsBits (B.toQ (.inl g₁) x') u).length ≤ 18 * ℓ + 2 ^ 23
        rw [hpq']
        intro u hu
        subst hu
        exact (sessPrimDefault_ans_bits_le ℓ Pt hPt pq.1).trans (by omega)
      · have hpq : B.toQ (.inr (.inl g₂)) x' = .inl ⟨.samplePt, ()⟩ :=
          sessBase_toQ_smp_eq (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) hI g₂ x'
        refine hPrimA (.inr (.inl g₂)) x' _ (by intro _ h; cases h) ?_
        have hfb := B.fwd_back (.inr (.inl g₂)) x' u
        change (primAddAnsBits (B.toQ (.inr (.inl g₂)) x')
          (B.ansFwd (.inr (.inl g₂)) x' (B.ansBack (.inr (.inl g₂)) x' u))).length ≤ 18 * ℓ + 2 ^ 23
        rw [hfb]
        clear hfb
        revert u hu
        change ∀ u : (sessPrimSpec ℓ Pt + W).Range (B.toQ (.inr (.inl g₂)) x'),
          u = advDflt ℓ Pt W (.inr (B.toQ (.inr (.inl g₂)) x')) →
          (primAddAnsBits (B.toQ (.inr (.inl g₂)) x') u).length ≤ 18 * ℓ + 2 ^ 23
        rw [hpq]
        intro u hu
        subst hu
        exact (hPt default).trans (by omega)
      · subst hu
        exact hChDflt g₀ x'
    · intro g₁ x' _ u hu
      refine sessBase_apply_wire hI (.inl g₁) x' (F := fun i v => v ∈ support (P.simAdv W i))
        (fun v hv => ?_) u hu
      obtain ⟨pq, hpq⟩ := sessBase_toQ_inl_is_prim (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hI g₁ x'
      have hpq' : B.toQ (.inl g₁) x' = .inl pq := hpq
      refine hPrimA (.inl g₁) x' _ (by intro _ h; cases h) ?_
      have hfb := B.fwd_back (.inl g₁) x' v
      change (primAddAnsBits (B.toQ (.inl g₁) x')
        (B.ansFwd (.inl g₁) x' (B.ansBack (.inl g₁) x' v))).length ≤ 18 * ℓ + 2 ^ 23
      rw [hfb]
      clear hfb
      revert v hv
      change ∀ v : (sessPrimSpec ℓ Pt + W).Range (B.toQ (.inl g₁) x'),
        v ∈ support (P.simAdv W (.inr (B.toQ (.inl g₁) x'))) →
        (primAddAnsBits (B.toQ (.inl g₁) x') v).length ≤ 18 * ℓ + 2 ^ 23
      rw [hpq']
      intro v hv
      change v ∈ support (liftM (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam pq) :
        OracleComp (unifSpec + W) _) at hv
      rw [← liftComp_eq_liftM, support_liftComp] at hv
      exact sessPrimImpl_ans_bits_le ℓ Pt hPt C K Dh encPt encT decT lam pq v hv
    · intro g₂ x' _ u hu
      refine sessBase_apply_wire hI (.inr (.inl g₂)) x' (F := fun i v => v ∈ support (P.simAdv W i))
        (fun v hv => ?_) u hu
      have hpq : B.toQ (.inr (.inl g₂)) x' = .inl ⟨.samplePt, ()⟩ :=
        sessBase_toQ_smp_eq (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hI g₂ x'
      refine hPrimA (.inr (.inl g₂)) x' _ (by intro _ h; cases h) ?_
      have hfb := B.fwd_back (.inr (.inl g₂)) x' v
      change (primAddAnsBits (B.toQ (.inr (.inl g₂)) x')
        (B.ansFwd (.inr (.inl g₂)) x' (B.ansBack (.inr (.inl g₂)) x' v))).length ≤ 18 * ℓ + 2 ^ 23
      rw [hfb]
      clear hfb
      revert v hv
      change ∀ v : (sessPrimSpec ℓ Pt + W).Range (B.toQ (.inr (.inl g₂)) x'),
        v ∈ support (P.simAdv W (.inr (B.toQ (.inr (.inl g₂)) x'))) →
        (primAddAnsBits (B.toQ (.inr (.inl g₂)) x') v).length ≤ 18 * ℓ + 2 ^ 23
      rw [hpq]
      intro v hv
      change v ∈ support (liftM (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam ⟨.samplePt, ()⟩) :
        OracleComp (unifSpec + W) _) at hv
      rw [← liftComp_eq_liftM, support_liftComp] at hv
      exact sessPrimImpl_ans_bits_le ℓ Pt hPt C K Dh encPt encT decT lam ⟨.samplePt, ()⟩ v hv
    · intro g₀ x' _ y hy
      exact hChWFit g₀ x' y hy

end SimBridge

/-! ## §2. Nat-Precise & Byte-Precise `OpHooks` (`sessOpHooks`) and Per-Tag `IfHooks` -/

section Hooks

/-- Leaf blob cap `768 * ioCap b W` on `atomicSig ℓ Pt`. -/
@[expose] def sessCap (ℓ : ℕ) (Pt : Type) : (atomicSig ℓ Pt).Base → ℕ → ℕ :=
  lenCap (S := atomicSig ℓ Pt) 768

theorem sessCap_sound (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    CapSound (aEnc ℓ Pt) (sessCap ℓ Pt) :=
  lenCap_sound (aEnc ℓ Pt) 768 (atomicLeafIO ℓ Pt hPt).len_le (atomicSig_ioCapSound ℓ Pt)

/-- Encoded bit length of `Bytes` (`List (BitVec 8)`) under `aEnc ℓ Pt`. -/
theorem aEnc_bytes_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ+)
    (x : (atomicSig ℓ Pt).den (.bytes w)) :
    (aEnc ℓ Pt (.bytes w) x).length = 9 * x.length + 1 := by
  change (BitCodec.encode (α := List (BitVec 8)) x).length = 9 * x.length + 1
  rw [encodeList_const_length (α := BitVec 8) 8 (fun b => by simp) x]
  ring

/-- Encoded bit length of `SignalPqxdh.Bytes` (`List UInt8`) under `aEnc ℓ Pt`. -/
theorem aEnc_pbytes_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ+)
    (x : (atomicSig ℓ Pt).den (.pbytes w)) :
    (aEnc ℓ Pt (.pbytes w) x).length = 9 * x.length + 1 :=
  pb_encode_length (ℓ := ℓ) (Pt := Pt) w x

private theorem len_le_blocks (n w : ℕ) (hw : 0 < w) : n ≤ w * ((n + w - 1) / w) := by
  have h1 := Nat.div_add_mod (n + w - 1) w
  have h2 := Nat.mod_lt (n + w - 1) hw
  omega

/-- Replace the encoding-length component of a base shape on `atomicSig ℓ Pt`. -/
@[expose] def setBaseE {ℓ : ℕ} {Pt : Type} :
    (t : Ty (atomicSig ℓ Pt)) → Shp t → ℕ → Shp t
  | .base _, s, e => ((show ℕ × ℕ from s).1, e)
  | _, s, _ => s

/-- Pure operators given tighter nat or byte-length output shapes in `sessPureHooks`. -/
@[expose] def isSessPureOverride : AtomicPureOp → Bool
  | .pbytesLen _ | .bytesLen _ | .finVal _ | .u8ToNat | .pu32ToNat | .u32ToNat | .u64ToNat
  | .pbytesLit _ _ | .pbytesCat _ _ | .pbytesCons _ _ | .pbytesWiden _ _ | .pbytesTakeK _ _
  | .pbytesTake _ | .pbytesDrop _ | .pbVarint
  | .bytesLit _ _ | .bytesCat _ _ | .bytesAppend8 | .bytesAppend16 | .bytesCons _ _
  | .bytesWiden _ _ | .bytesTakeK _ _ | .bytesTake _ | .bytesDrop _
  | .pbytesToBytes _ | .bytesToPbytes _
  | .u32BeBytes | .u64LeBytes | .bv128ToBytes16 | .bv256ToPbytes32 | .bv256ToBytes32
  | .bv512ToBytes64 | .bv512ToPbytes64 | .idKeySerialize | .pkSerialize
  | .plainToBytes | .wrapWhisperWire | .wrapPreKeyWire | .spqrAssembleMsg
  | .splitWhisperWire | .signalMsgParse => true
  | _ => false

/-- Tighter output shapes on `atomicPureOps ℓ Pt`. -/
@[expose] def sessPureShp (ℓ : ℕ) (Pt : Type) :
    (o : AtomicPureOp) → Shp ((atomicPureOps ℓ Pt).dom o) → Shp ((atomicPureOps ℓ Pt).cod o)
  | .pbytesLen w, s => (w : ℕ) * (show ℕ × ℕ from s).1
  | .bytesLen w, s => (w : ℕ) * (show ℕ × ℕ from s).1
  | .finVal n, _ => n - 1
  | .u8ToNat, _ => 255
  | .pu32ToNat, _ | .u32ToNat, _ => 2 ^ 32 - 1
  | .u64ToNat, _ => 2 ^ 64 - 1
  | .pbytesLit w v, _ => (((v.length + w.val - 1) / w.val : ℕ), 9 * v.length + 1)
  | .bytesLit w v, _ => (((v.length + w.val - 1) / w.val : ℕ), 9 * v.length + 1)
  | .pbytesTake w, s =>
      let m : ℕ := (show ℕ × (ℕ × ℕ) from s).1
      let xs : ℕ × ℕ := (show ℕ × (ℕ × ℕ) from s).2
      ((min ((m + w.val - 1) / w.val) xs.1 : ℕ), min (9 * m + 1) xs.2)
  | .bytesTake w, s =>
      let m : ℕ := (show ℕ × (ℕ × ℕ) from s).1
      let xs : ℕ × ℕ := (show ℕ × (ℕ × ℕ) from s).2
      ((min ((m + w.val - 1) / w.val) xs.1 : ℕ), min (9 * m + 1) xs.2)
  | .pbytesTakeK _ k, s => ((1 : ℕ), min (9 * k.val + 1) (show ℕ × ℕ from s).2)
  | .bytesTakeK _ k, s => ((1 : ℕ), min (9 * k.val + 1) (show ℕ × ℕ from s).2)
  | .pbytesDrop _, s => (show ℕ × (ℕ × ℕ) from s).2
  | .bytesDrop _, s => (show ℕ × (ℕ × ℕ) from s).2
  | .pbytesCat m n, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod (.pbytesCat m n))
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp (.pbytesCat m n) s)
        ((show (ℕ × ℕ) × (ℕ × ℕ) from s).1.2 + (show (ℕ × ℕ) × (ℕ × ℕ) from s).2.2 - 1)
  | .bytesCat m n, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod (.bytesCat m n))
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp (.bytesCat m n) s)
        ((show (ℕ × ℕ) × (ℕ × ℕ) from s).1.2 + (show (ℕ × ℕ) × (ℕ × ℕ) from s).2.2 - 1)
  | .bytesAppend8, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod .bytesAppend8)
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp .bytesAppend8 s)
        ((show (ℕ × ℕ) × (ℕ × ℕ) from s).1.2 + 72)
  | .bytesAppend16, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod .bytesAppend16)
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp .bytesAppend16 s)
        ((show (ℕ × ℕ) × (ℕ × ℕ) from s).1.2 + 144)
  | .pbytesCons b w, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod (.pbytesCons b w))
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp (.pbytesCons b w) s)
        ((show ℕ × ℕ from s).2 + 9)
  | .bytesCons b w, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod (.bytesCons b w))
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp (.bytesCons b w) s)
        ((show ℕ × ℕ from s).2 + 9)
  | .pbytesWiden w d, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod (.pbytesWiden w d))
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp (.pbytesWiden w d) s)
        (show ℕ × ℕ from s).2
  | .bytesWiden w d, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod (.bytesWiden w d))
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp (.bytesWiden w d) s)
        (show ℕ × ℕ from s).2
  | .pbytesToBytes _, s => ((show ℕ × ℕ from s).1, (show ℕ × ℕ from s).2)
  | .bytesToPbytes _, s => ((show ℕ × ℕ from s).1, (show ℕ × ℕ from s).2)
  | .pbVarint, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod .pbVarint)
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp .pbVarint s)
        (9 * (bits (show ℕ from s) + 1) + 1)
  | .u32BeBytes, _ => ((1 : ℕ), 9 * 4 + 1)
  | .u64LeBytes, _ => ((1 : ℕ), 9 * 8 + 1)
  | .bv128ToBytes16, _ => ((1 : ℕ), 9 * 16 + 1)
  | .bv256ToPbytes32, _ | .bv256ToBytes32, _ => ((1 : ℕ), 9 * 32 + 1)
  | .bv512ToBytes64, _ | .bv512ToPbytes64, _ => ((1 : ℕ), 9 * 64 + 1)
  | .idKeySerialize, _ | .pkSerialize, _ => ((1 : ℕ), 9 * 33 + 1)
  | .plainToBytes, _ => (((ℓ + 31) / 32 : ℕ), 9 * ℓ + 1)
  | .wrapWhisperWire, _ => (((2 * ℓ + 832 + 31) / 32 : ℕ), 9 * (2 * ℓ + 832) + 1)
  | .wrapPreKeyWire, _ => (((2 * ℓ + 2688 + 31) / 32 : ℕ), 9 * (2 * ℓ + 2688) + 1)
  | .spqrAssembleMsg, _ => ((3 : ℕ), 9 * 96 + 1)
  | .splitWhisperWire, s => (show ℕ × ℕ from s)
  | .signalMsgParse, s =>
      let bs : ℕ × ℕ := (show ℕ × ℕ from s)
      (((1, 8), ((2, 256), ((1, 32), (1, 32)))), (bs, (bs, bs)))
  | o, s => (genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp o s

/-- Nat-precise & byte-precise `OpHooks` on `atomicPureOps ℓ Pt`. -/
@[expose] def sessPureHooks (ℓ : ℕ) (Pt : Type) : OpHooks (atomicPureOps ℓ Pt) :=
  let H0 := genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)
  overrideHooks H0 { opShp := sessPureShp ℓ Pt, opIo := H0.opIo } isSessPureOverride

set_option linter.unusedSimpArgs false in
theorem sessPureHooks_sound (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    (sessPureHooks ℓ Pt).Sound (aEnc ℓ Pt) := by
  have hcap := sessCap_sound ℓ Pt hPt
  have hSig := atomicSig_ioCapSound ℓ Pt
  have hG := genOpHooks_sound (aEnc ℓ Pt) (atomicPureOps ℓ Pt) (sessCap ℓ Pt) hcap
    (ReductionDsl.atomicPureOps_sizeHonest ℓ Pt) hSig
  refine override_sound (aEnc ℓ Pt) _ _ isSessPureOverride hG ?_
  intro p ho s x hx
  have hgp := hG p s x hx
  refine ⟨?_, hgp.2⟩
  cases p <;> simp only [isSessPureOverride, Bool.false_eq_true] at ho <;>
    dsimp only [atomicPureOps, AtomicPureOp.eval, sessPureShp, setBaseE, Sat] at hx ⊢
  case pbytesLen w =>
    show (x.length : ℕ) ≤ (w : ℕ) * s.1
    exact (len_le_blocks x.length w w.pos).trans (Nat.mul_le_mul_left _ hx.1)
  case bytesLen w =>
    show (x.length : ℕ) ≤ (w : ℕ) * s.1
    exact (len_le_blocks x.length w w.pos).trans (Nat.mul_le_mul_left _ hx.1)
  case finVal n =>
    show (x.val : ℕ) ≤ n - 1
    have := x.isLt; omega
  case u8ToNat =>
    show (x.toNat : ℕ) ≤ 255
    have := x.isLt; omega
  case pu32ToNat =>
    show (x.toNat : ℕ) ≤ 2 ^ 32 - 1
    have := x.toBitVec.isLt; simpa using Nat.le_pred_of_lt this
  case u32ToNat =>
    show (x.toNat : ℕ) ≤ 2 ^ 32 - 1
    have := x.isLt; omega
  case u64ToNat =>
    show (x.toNat : ℕ) ≤ 2 ^ 64 - 1
    have := x.isLt; omega
  case pbytesLit w v =>
    refine ⟨le_rfl, ?_⟩
    rw [aEnc_pbytes_length]
  case bytesLit w v =>
    refine ⟨le_rfl, ?_⟩
    rw [aEnc_bytes_length]
  case pbytesTake w =>
    rcases x with ⟨m, xs⟩
    rcases s with ⟨sm, sb, se⟩
    obtain ⟨hm, hb, he⟩ := hx
    rw [aEnc_pbytes_length] at he
    refine ⟨?_, ?_⟩
    · show ((xs.take m).length + w - 1) / w ≤ min ((sm + w - 1) / w) sb
      rw [List.length_take]
      exact le_min
        (Nat.div_le_div_right
          (Nat.sub_le_sub_right (Nat.add_le_add_right ((Nat.min_le_left m xs.length).trans hm) (w : ℕ)) 1))
        ((Nat.div_le_div_right
          (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.min_le_right m xs.length) (w : ℕ)) 1)).trans hb)
    · rw [aEnc_pbytes_length, List.length_take]
      rcases le_total m xs.length with hle | hle
      · rw [Nat.min_eq_left hle]
        exact le_min (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hm) 1)
          ((Nat.add_le_add_right (Nat.mul_le_mul_left 9 hle) 1).trans he)
      · rw [Nat.min_eq_right hle]
        exact le_min ((Nat.add_le_add_right (Nat.mul_le_mul_left 9 hle) 1).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hm) 1)) he
  case bytesTake w =>
    rcases x with ⟨m, xs⟩
    rcases s with ⟨sm, sb, se⟩
    obtain ⟨hm, hb, he⟩ := hx
    rw [aEnc_bytes_length] at he
    refine ⟨?_, ?_⟩
    · show ((xs.take m).length + w - 1) / w ≤ min ((sm + w - 1) / w) sb
      rw [List.length_take]
      exact le_min
        (Nat.div_le_div_right
          (Nat.sub_le_sub_right (Nat.add_le_add_right ((Nat.min_le_left m xs.length).trans hm) (w : ℕ)) 1))
        ((Nat.div_le_div_right
          (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.min_le_right m xs.length) (w : ℕ)) 1)).trans hb)
    · rw [aEnc_bytes_length, List.length_take]
      rcases le_total m xs.length with hle | hle
      · rw [Nat.min_eq_left hle]
        exact le_min (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hm) 1)
          ((Nat.add_le_add_right (Nat.mul_le_mul_left 9 hle) 1).trans he)
      · rw [Nat.min_eq_right hle]
        exact le_min ((Nat.add_le_add_right (Nat.mul_le_mul_left 9 hle) 1).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hm) 1)) he
  case pbytesTakeK w k =>
    obtain ⟨_, he⟩ := hx
    rw [aEnc_pbytes_length] at he
    have hk := k.pos
    have ht := List.length_take_le k.val x
    have hle : (x.take k).length ≤ x.length := by rw [List.length_take]; exact Nat.min_le_right _ _
    refine ⟨?_, ?_⟩
    · show ((x.take k).length + k - 1) / k ≤ 1
      have : (x.take k).length + k - 1 < 2 * (k : ℕ) := by omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk).2 (by omega))
    · rw [aEnc_pbytes_length]; omega
  case bytesTakeK w k =>
    obtain ⟨_, he⟩ := hx
    rw [aEnc_bytes_length] at he
    have hk := k.pos
    have ht := List.length_take_le k.val x
    have hle : (x.take k).length ≤ x.length := by rw [List.length_take]; exact Nat.min_le_right _ _
    refine ⟨?_, ?_⟩
    · show ((x.take k).length + k - 1) / k ≤ 1
      have : (x.take k).length + k - 1 < 2 * (k : ℕ) := by omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk).2 (by omega))
    · rw [aEnc_bytes_length]; omega
  case pbytesDrop w =>
    obtain ⟨_, hb, he⟩ := hx
    rw [aEnc_pbytes_length] at he
    refine ⟨?_, ?_⟩
    · show ((x.2.drop x.1).length + w - 1) / w ≤ s.2.1
      rw [List.length_drop]
      exact (Nat.div_le_div_right (by omega)).trans hb
    · rw [aEnc_pbytes_length, List.length_drop]; omega
  case bytesDrop w =>
    obtain ⟨_, hb, he⟩ := hx
    rw [aEnc_bytes_length] at he
    refine ⟨?_, ?_⟩
    · show ((x.2.drop x.1).length + w - 1) / w ≤ s.2.1
      rw [List.length_drop]
      exact (Nat.div_le_div_right (by omega)).trans hb
    · rw [aEnc_bytes_length, List.length_drop]; omega
  case pbytesCat m n =>
    have h1 := hx.1.2; have h2 := hx.2.2
    rw [aEnc_pbytes_length] at h1 h2
    refine ⟨hgp.1.1, ?_⟩
    rw [aEnc_pbytes_length, List.length_append]
    omega
  case bytesCat m n =>
    have h1 := hx.1.2; have h2 := hx.2.2
    rw [aEnc_bytes_length] at h1 h2
    refine ⟨hgp.1.1, ?_⟩
    rw [aEnc_bytes_length, List.length_append]
    omega
  case bytesAppend8 =>
    have h1 := hx.1.2
    rw [aEnc_bytes_length] at h1
    have ht := List.length_take_le 8 x.2
    refine ⟨hgp.1.1, ?_⟩
    rw [aEnc_bytes_length, List.length_append]
    omega
  case bytesAppend16 =>
    have h1 := hx.1.2
    rw [aEnc_bytes_length] at h1
    have ht := List.length_take_le 16 x.2
    refine ⟨hgp.1.1, ?_⟩
    rw [aEnc_bytes_length, List.length_append]
    omega
  case pbytesCons b w =>
    have h1 := hx.2
    rw [aEnc_pbytes_length] at h1
    refine ⟨hgp.1.1, ?_⟩
    rw [aEnc_pbytes_length, List.length_cons]
    omega
  case bytesCons b w =>
    have h1 := hx.2
    rw [aEnc_bytes_length] at h1
    refine ⟨hgp.1.1, ?_⟩
    rw [aEnc_bytes_length, List.length_cons]
    omega
  case pbytesWiden w d =>
    refine ⟨hgp.1.1, ?_⟩
    have h1 := hx.2
    rw [aEnc_pbytes_length] at h1 ⊢
    exact h1
  case bytesWiden w d =>
    refine ⟨hgp.1.1, ?_⟩
    have h1 := hx.2
    rw [aEnc_bytes_length] at h1 ⊢
    exact h1
  case pbytesToBytes w =>
    obtain ⟨hb, he⟩ := hx
    rw [aEnc_pbytes_length] at he
    have hl : (CryptoVerification.E2E.ofU8 x).length = x.length := by
      simp [CryptoVerification.E2E.ofU8]
    refine ⟨?_, ?_⟩
    · show ((CryptoVerification.E2E.ofU8 x).length + w - 1) / w ≤ s.1
      rw [hl]; exact hb
    · rw [aEnc_bytes_length, hl]; exact he
  case bytesToPbytes w =>
    obtain ⟨hb, he⟩ := hx
    rw [aEnc_bytes_length] at he
    have hl : (CryptoVerification.E2E.toU8 x).length = x.length := by
      simp [CryptoVerification.E2E.toU8]
    refine ⟨?_, ?_⟩
    · show ((CryptoVerification.E2E.toU8 x).length + w - 1) / w ≤ s.1
      rw [hl]; exact hb
    · rw [aEnc_pbytes_length, hl]; exact he
  case pbVarint =>
    have h1 := pbVarint_length_le_bits x
    have h2 : bits x ≤ bits s := bits_mono hx
    refine ⟨hgp.1.1, ?_⟩
    show (aEnc ℓ Pt (.pbytes 8) (SignalPqxdh.pbVarint x)).length ≤ 9 * (bits s + 1) + 1
    rw [aEnc_pbytes_length]
    omega
  case u32BeBytes =>
    refine ⟨by simp [atomicPureOps, AtomicPureOp.eval, CryptoGames.HMAC.toBEBytes,
      AtomicSort.blocks], ?_⟩
    rw [aEnc_bytes_length]
    simp [atomicPureOps, AtomicPureOp.eval, CryptoGames.HMAC.toBEBytes]
  case u64LeBytes =>
    refine ⟨by simp [atomicPureOps, AtomicPureOp.eval, ReductionDsl.toLEBytes,
      AtomicSort.blocks], ?_⟩
    rw [aEnc_bytes_length]
    simp [atomicPureOps, AtomicPureOp.eval, ReductionDsl.toLEBytes]
  case bv128ToBytes16 =>
    refine ⟨by simp [atomicPureOps, AtomicPureOp.eval, ReductionDsl.toLEBytes,
      AtomicSort.blocks], ?_⟩
    rw [aEnc_bytes_length]
    simp [atomicPureOps, AtomicPureOp.eval, ReductionDsl.toLEBytes]
  case bv256ToPbytes32 =>
    refine ⟨by simp [atomicPureOps, AtomicPureOp.eval, SignalPqxdh.word256ToBytes,
      AtomicSort.blocks], ?_⟩
    rw [aEnc_pbytes_length]
    simp [atomicPureOps, AtomicPureOp.eval, SignalPqxdh.word256ToBytes]
  case bv256ToBytes32 =>
    refine ⟨by simp [atomicPureOps, AtomicPureOp.eval, CryptoGames.HMAC.keyToBytes32,
      AtomicSort.blocks], ?_⟩
    rw [aEnc_bytes_length]
    simp [atomicPureOps, AtomicPureOp.eval, CryptoGames.HMAC.keyToBytes32]
  case bv512ToBytes64 =>
    refine ⟨by simp [atomicPureOps, AtomicPureOp.eval,
      CryptoVerification.LibsignalSpqrV1.coinBytes_length, AtomicSort.blocks], ?_⟩
    rw [aEnc_bytes_length]
    simp [atomicPureOps, AtomicPureOp.eval, CryptoVerification.LibsignalSpqrV1.coinBytes_length]
  case bv512ToPbytes64 =>
    refine ⟨by simp [atomicPureOps, AtomicPureOp.eval, CryptoVerification.E2E.toU8,
      CryptoVerification.LibsignalSpqrV1.coinBytes_length, AtomicSort.blocks], ?_⟩
    rw [aEnc_pbytes_length]
    simp [atomicPureOps, AtomicPureOp.eval, CryptoVerification.E2E.toU8,
      CryptoVerification.LibsignalSpqrV1.coinBytes_length]
  case idKeySerialize =>
    refine ⟨by simp [atomicPureOps, AtomicPureOp.eval, IdentityKey.serialize, PublicKey.serialize,
      AtomicSort.blocks], ?_⟩
    rw [aEnc_bytes_length]
    simp [atomicPureOps, AtomicPureOp.eval, IdentityKey.serialize, PublicKey.serialize]
  case pkSerialize =>
    refine ⟨by simp [atomicPureOps, AtomicPureOp.eval, PublicKey.serialize, AtomicSort.blocks], ?_⟩
    rw [aEnc_bytes_length]
    simp [atomicPureOps, AtomicPureOp.eval, PublicKey.serialize]
  case plainToBytes =>
    refine ⟨by simp [atomicPureOps, AtomicPureOp.eval, AtomicSort.blocks], ?_⟩
    rw [aEnc_bytes_length]
    simp [atomicPureOps, AtomicPureOp.eval]
  case wrapWhisperWire =>
    have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
    have hlen : (AtomicPureOp.eval ℓ Pt .wrapWhisperWire x).length ≤ 2 * ℓ + 832 := by
      dsimp only [AtomicPureOp.eval]
      split
      · simp
      · have := List.length_take_le (32 * (2 * (ℓ / 32) + 26))
          (CryptoVerification.E2E.wireWhisper :: x)
        omega
    change ((AtomicPureOp.eval ℓ Pt .wrapWhisperWire x).length + 31) / 32 ≤
        (2 * ℓ + 832 + 31) / 32 ∧
      (aEnc ℓ Pt (.bytes 32) (AtomicPureOp.eval ℓ Pt .wrapWhisperWire x)).length ≤
        9 * (2 * ℓ + 832) + 1
    refine ⟨Nat.div_le_div_right (Nat.add_le_add_right hlen 31), ?_⟩
    rw [aEnc_bytes_length]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 9 hlen) 1
  case wrapPreKeyWire =>
    have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
    have hlen : (AtomicPureOp.eval ℓ Pt .wrapPreKeyWire x).length ≤ 2 * ℓ + 2688 := by
      dsimp only [AtomicPureOp.eval]
      split
      · simp
      · exact (List.length_take_le (32 * (2 * (ℓ / 32) + 84)) _).trans (by omega)
    change ((AtomicPureOp.eval ℓ Pt .wrapPreKeyWire x).length + 31) / 32 ≤
        (2 * ℓ + 2688 + 31) / 32 ∧
      (aEnc ℓ Pt (.bytes 32) (AtomicPureOp.eval ℓ Pt .wrapPreKeyWire x)).length ≤
        9 * (2 * ℓ + 2688) + 1
    refine ⟨Nat.div_le_div_right (Nat.add_le_add_right hlen 31), ?_⟩
    rw [aEnc_bytes_length]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 9 hlen) 1
  case spqrAssembleMsg =>
    have hlen : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length ≤ 96 := by
      dsimp only [AtomicPureOp.eval]
      exact List.length_take_le 96 _
    change ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length + 31) / 32 ≤ 3 ∧
      (aEnc ℓ Pt (.bytes 32) (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x)).length ≤ 9 * 96 + 1
    refine ⟨(Nat.div_le_div_right (Nat.add_le_add_right hlen 31)).trans (by decide), ?_⟩
    rw [aEnc_bytes_length]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 9 hlen) 1
  case splitWhisperWire =>
    rcases s with ⟨sb, se⟩
    obtain ⟨hb, he⟩ := hx
    rw [aEnc_bytes_length] at he
    cases x with
    | nil => exact trivial
    | cons b body =>
        dsimp only
        split
        · dsimp only [AtomicPureOp.cod, Sat]
          refine ⟨?_, ?_⟩
          · show (body.length + 31) / 32 ≤ sb
            have hbl : body.length + 31 ≤ (b :: body).length + 31 := by simp
            exact (Nat.div_le_div_right hbl).trans hb
          · rw [aEnc_bytes_length]; simp only [List.length_cons] at he; omega
        · exact trivial
  case signalMsgParse =>
    rcases s with ⟨sb, se⟩
    obtain ⟨hb, he⟩ := hx
    rw [aEnc_bytes_length] at he
    split
    · rename_i m _
      have hsub : ∀ ys : Bytes, ys.length ≤ x.length →
          Sat (aEnc ℓ Pt) (.base (.bytes 32)) (sb, se) ys := fun ys hys =>
        ⟨(Nat.div_le_div_right (Nat.add_le_add_right hys 31)).trans hb, by
          show (aEnc ℓ Pt (.bytes 32) ys).length ≤ se
          rw [aEnc_bytes_length]; omega⟩
      refine ⟨⟨⟨le_rfl, ?_⟩, ⟨⟨le_rfl, ?_⟩, ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩⟩⟩,
        ⟨hsub _ (List.length_take_le x.length m.ciphertext),
         ⟨hsub _ (List.length_take_le x.length m.pqRatchet), ?_⟩⟩⟩
      · change (BitCodec.encode m.messageVersion).length ≤ 8
        rw [encode_bitvec_len]
      · change (BitCodec.encode m.senderRatchetKey).length ≤ 256
        rw [pk_len]
      · change (BitCodec.encode m.counter).length ≤ 32
        rw [encode_bitvec_len]
      · change (BitCodec.encode m.previousCounter).length ≤ 32
        rw [encode_bitvec_len]
      · cases m.addresses with
        | none => exact trivial
        | some ad => exact hsub _ (List.length_take_le x.length ad)
    · exact trivial

/-- Lift `OpHooks` across `Ops.sum O₁ O₂`. -/
@[expose] def sumOpHooks {S : Sig} {O₁ O₂ : Ops S} (H₁ : OpHooks O₁) (H₂ : OpHooks O₂) :
    OpHooks (Ops.sum O₁ O₂) where
  opShp
    | .inl o₁, s => H₁.opShp o₁ s
    | .inr o₂, s => H₂.opShp o₂ s
  opIo
    | .inl o₁, s => H₁.opIo o₁ s
    | .inr o₂, s => H₂.opIo o₂ s

theorem sumOpHooks_sound {S : Sig} {O₁ O₂ : Ops S}
    {enc : (b : S.Base) → S.den b → List Bool} {H₁ : OpHooks O₁} {H₂ : OpHooks O₂}
    (h₁ : H₁.Sound enc) (h₂ : H₂.Sound enc) :
    (sumOpHooks H₁ H₂).Sound enc
  | .inl o₁, s, x, hx => h₁ o₁ s x hx
  | .inr o₂, s, x, hx => h₂ o₂ s x hx

/-- Nat-precise and byte-precise `OpHooks` on `atomicSessionOps` (lifting `sessPureHooks` across the
4 `Ops.sum` layers). -/
@[expose] def sessOpHooks (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OpHooks (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  sumOpHooks
    (sumOpHooks
      (sumOpHooks
        (sumOpHooks (sessPureHooks ℓ Pt)
          (genOpHooks _ (sessCap ℓ Pt)))
        (genOpHooks _ (sessCap ℓ Pt)))
      (genOpHooks _ (sessCap ℓ Pt)))
    (genOpHooks _ (sessCap ℓ Pt))

/-- Exact bit-length + `.nat`-ceiling shape constructor (`0` `2 ^ B` blowup on `.nat`). -/
@[expose] def ofCapAndNat {ℓ : ℕ} {Pt : Type} (capBits capNat : ℕ) :
    (t : Ty (atomicSig ℓ Pt)) → Shp t
  | .base _ => ((capBits + 2 : ℕ), capBits)
  | .unit => ()
  | .bool => ()
  | .nat => capNat
  | .opt t => ofCapAndNat capBits capNat t
  | .prod t u => (ofCapAndNat capBits capNat t, ofCapAndNat capBits capNat u)
  | .sum t u => (ofCapAndNat capBits capNat t, ofCapAndNat capBits capNat u)
  | .list t => (capBits, ofCapAndNat capBits capNat t)
  | .tbl t => ofCapAndNat capBits capNat t

theorem caps_ofCapAndNat {ℓ w capBits capNat : ℕ} {Pt : Type}
    (hb : Fits w capBits) (hn : Fits w capNat) :
    ∀ t : Ty (atomicSig ℓ Pt), Caps w t (ofCapAndNat capBits capNat t)
  | .base _ => hb
  | .unit | .bool => trivial
  | .nat => hn
  | .opt t | .tbl t => caps_ofCapAndNat hb hn t
  | .prod t u | .sum t u => ⟨caps_ofCapAndNat hb hn t, caps_ofCapAndNat hb hn u⟩
  | .list t => ⟨hb, caps_ofCapAndNat hb hn t⟩

theorem natLeavesLt_of_layNoNatTag {ℓ : ℕ} {Pt : Type} (B : ℕ) :
    ∀ {t : Ty (atomicSig ℓ Pt)} (L : Lay t),
      layNoNatTag L = true → ∀ v : t.denote, NatLeavesLt B t v
  | _, .unit, _, _ | _, .bool, _, _ | _, .base _ _, _, _ => trivial
  | _, .nat, h, _ | _, .natFix _, h, _ | _, .tag _, h, _ => Bool.noConfusion h
  | _, .opt _, _, none => trivial
  | _, .opt L, h, some a => natLeavesLt_of_layNoNatTag B L h a
  | _, .prod Lt Lu, h, (a, b) =>
      ⟨natLeavesLt_of_layNoNatTag B Lt (Bool.and_eq_true_iff.1 h).1 a,
       natLeavesLt_of_layNoNatTag B Lu (Bool.and_eq_true_iff.1 h).2 b⟩
  | _, .sum Lt _, h, .inl a =>
      natLeavesLt_of_layNoNatTag B Lt (Bool.and_eq_true_iff.1 h).1 a
  | _, .sum _ Lu, h, .inr b =>
      natLeavesLt_of_layNoNatTag B Lu (Bool.and_eq_true_iff.1 h).2 b
  | _, .list L, h, _ => fun x _ => natLeavesLt_of_layNoNatTag B L h x

private theorem natToBits_length_pos : ∀ n : ℕ, 0 < n → (natToBits n).length = bits n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ k =>
      rw [natToBits, List.length_cons]
      unfold bits
      rcases Nat.lt_or_ge (k + 1) 2 with hlt | hge
      · have : k = 0 := by omega
        subst this; simp [natToBits]
      · have hdiv : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
        have hpos : 0 < (k + 1) / 2 := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
        have h1 := ih ((k + 1) / 2) hdiv hpos
        unfold bits at h1
        rw [Nat.log_of_one_lt_of_le (by omega) hge, h1]

private theorem adm_base_blocks_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (b : (atomicSig ℓ Pt).Base) (ha : adm ℓ Pt (.base b) = true) (v : (atomicSig ℓ Pt).den b) :
    (atomicSig ℓ Pt).sz b v ≤ (aEnc ℓ Pt b v).length + 2 := by
  cases b with
  | pbytes w =>
      rw [aEnc_pbytes_length]
      have : (v.length + w - 1) / w ≤ v.length := by
        have hw := w.pos
        have hmul := Nat.mul_le_mul_left v.length hw
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hw).2 (by rw [Nat.succ_mul]; omega))
      show (v.length + w - 1) / w ≤ 9 * v.length + 1 + 2
      omega
  | bytes w =>
      rw [aEnc_bytes_length]
      have : (v.length + w - 1) / w ≤ v.length := by
        have hw := w.pos
        have hmul := Nat.mul_le_mul_left v.length hw
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hw).2 (by rw [Nat.succ_mul]; omega))
      show (v.length + w - 1) / w ≤ 9 * v.length + 1 + 2
      omega
  | plain =>
      change ℓ / 32 + 1 ≤ (BitCodec.encode v).length + 2
      rw [encode_plain_len]; omega
  | fin n =>
      change max 1 (bits v.val) ≤ (BitCodec.encode v.val).length + 2
      rw [encode_nat_length_eq]
      by_cases hv0 : v.val = 0
      · rw [hv0]; simp [bits, natToBits]
      · have hlen := natToBits_length_pos v.val (Nat.pos_of_ne_zero hv0)
        omega
  | pu32 | u8 | u32 | u64 | bv128 | bv256 | pt | bv512 | pk | idKey =>
      dsimp only [atomicSig, AtomicSort.blocks]; omega
  | ghostSt | binSt =>
      simp [adm, Computational.Proofs.WordRAM.Native.SessLay.aFrame] at ha

/-- Any `adm` value whose `sLayPt` encoding has length `≤ capBits` and `.nat` leaves `< capNat + 1`
satisfies `ofCapAndNat capBits capNat`. -/
theorem sat_ofCapAndNat_of_layEnc {ℓ capBits capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (v : t.denote),
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v).length ≤ capBits →
      NatLeavesLt (capNat + 1) t v →
      Sat (aEnc ℓ Pt) t (ofCapAndNat capBits capNat t) v
  | .base b, ha, v, hlen, _ => by
      simp only [sLayPt, layEnc] at hlen
      dsimp only [ofCapAndNat, Sat]
      exact ⟨(adm_base_blocks_le b ha v).trans (Nat.add_le_add_right hlen 2), hlen⟩
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, _, _, _, hnl => Nat.lt_succ_iff.mp hnl
  | .opt _, _, none, _, _ => trivial
  | .opt t, ha, some a, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact sat_ofCapAndNat_of_layEnc t ha a (Nat.le_of_succ_le hlen) hnl
  | .prod t u, ha, (a, b), hlen, hnl => by
      obtain ⟨hat, hau⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layEnc, List.length_append] at hlen
      exact ⟨sat_ofCapAndNat_of_layEnc t hat a (by omega) hnl.1,
             sat_ofCapAndNat_of_layEnc u hau b (by omega) hnl.2⟩
  | .sum t u, ha, .inl a, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact sat_ofCapAndNat_of_layEnc t (Bool.and_eq_true_iff.1 ha).1 a (Nat.le_of_succ_le hlen) hnl
  | .sum t u, ha, .inr b, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact sat_ofCapAndNat_of_layEnc u (Bool.and_eq_true_iff.1 ha).2 b (Nat.le_of_succ_le hlen) hnl
  | .list t, ha, l, hlen, hnl => by
      simp only [sLayPt, layEnc] at hlen
      dsimp only [ofCapAndNat, Sat]
      refine ⟨(Nat.le_of_lt (length_lt_layEncList (sLayPt ℓ Pt t (adm_noTbl t ha)) l)).trans hlen,
        fun x hx => sat_ofCapAndNat_of_layEnc t ha x
          ((mem_layEnc_le_layEncList (sLayPt ℓ Pt t (adm_noTbl t ha)) l x hx).trans hlen)
          (hnl x hx)⟩
  | .tbl _, ha, _, _, _ => (adm_noTbl _ ha).elim

/-- Per-tag `IfHooks` on `reSampI (sessBaseIface …) f`: samplers use `genIfHooks` (`ofB sessCap`),
while query answers use a caller-supplied per-tag shape `ansShpTag`. -/
@[expose] def sessIfHooksAt {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (ansShpTag :
      (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
        Shp ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g)) :
    IfHooks
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) where
  smpShp s sx :=
    ofB (sessCap ℓ Pt)
      (fitB _ sx +
        (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.sCost s)
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.sTy s)
  ansShp g _ := ansShpTag g

theorem sessIfHooksAt_smpSound {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (ansShpTag :
      (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
        Shp ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g)) :
    (sessIfHooksAt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hw0 ansShpTag).SmpSound (aEnc ℓ Pt) := by
  intro s sx x hx y hy
  exact Computational.Proofs.WordRAM.Compile.NatRangeHooks.sat_of_fits (aEnc ℓ Pt) (sessCap ℓ Pt)
    (sessCap_sound ℓ Pt hPt) _ _ _
    (sessReSampI_sampSizeHonest ℓ Pt W C K Dh encPt encT decT lam I hw0 s x _
      (Computational.Proofs.WordRAM.Compile.NatRangeHooks.fits_of_sat (aEnc ℓ Pt) _ sx x hx) y hy)

theorem sessIfHooksAt_ansSound {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (ansShpTag :
      (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
        Shp ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g))
    (hAns : ∀ g x y, A g x y →
      Sat (aEnc ℓ Pt) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (ansShpTag g) y) :
    (sessIfHooksAt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hw0 ansShpTag).AnsSound (aEnc ℓ Pt) A :=
  fun g _ x y _ hy => hAns g x y hy

end Hooks

/-! ## §3. `min`-Gated `.bytesEq`/`.pbytesEq` Excess (`sessGateHooks`) & `dynX` Bounds -/

section MinGateAndDynX

/-- Session leaf predicate on `atomicSig ℓ Pt`: blobs of `≤ L` bytes, party states of `≤ G` I/O
words. -/
@[expose] def sessLeaf (ℓ L G : ℕ) {Pt : Type} :
    (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → Prop
  | .pbytes _, x => x.length ≤ L
  | .bytes _, x => x.length ≤ L
  | .ghostSt, g => ReductionDsl.ghostStIo g ≤ G
  | .binSt, bs => ReductionDsl.binStIo bs ≤ G
  | _, _ => True

/-- Per-sort static I/O cap under `sessLeaf ℓ L G` (accounting for `Plain ℓ`'s `ℓ / 32 + 1` words). -/
@[expose] def sessLeafCap (ℓ L G : ℕ) : AtomicSort → ℕ
  | .pbytes _ | .bytes _ => (L + 31) / 32 + 1
  | .plain => ℓ / 32 + 1
  | .bv512 | .pk | .idKey => 2
  | .fin n => bits n / 256 + 1
  | .ghostSt | .binSt => G
  | _ => 1

theorem sessLeaf_io_le (ℓ L G : ℕ) {Pt : Type} :
    ∀ (b : (atomicSig ℓ Pt).Base) (x : (atomicSig ℓ Pt).den b),
      sessLeaf ℓ L G b x → (atomicSig ℓ Pt).io b x ≤ sessLeafCap ℓ L G b := by
  intro b x h
  cases b with
  | pbytes _ | bytes _ =>
      simp only [sessLeaf] at h
      show (x.length + 31) / 32 + 1 ≤ (L + 31) / 32 + 1
      have := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right h 31)
      omega
  | fin n =>
      show bits x.val / 256 + 1 ≤ bits n / 256 + 1
      have := Nat.div_le_div_right (c := 256) (bits_mono (Nat.le_of_lt x.isLt))
      omega
  | ghostSt | binSt => exact h
  | pu32 | u8 | u32 | u64 | bv128 | bv256 | pt | plain | bv512 | pk | idKey => exact le_rfl

/-- Excess of a base shape over `sessLeaf ℓ L G`. -/
@[expose] def sessExcB (L G : ℕ) : AtomicSort → ℕ × ℕ → ℕ
  | .pbytes w, s | .bytes w, s => min ((w : ℕ) * s.1 - L) (s.2 - (9 * L + 1))
  | .ghostSt, s => 64 * (s.1 + 1) ^ 3 - G
  | .binSt, s => 8 * (s.1 + 1) ^ 2 - G
  | _, _ => 0

/-- Excess of any `Ty (atomicSig ℓ Pt)` shape over `(L, G, Nb, K)`. -/
@[expose] def sessExc {ℓ : ℕ} {Pt : Type} (L G Nb K : ℕ) :
    (t : Ty (atomicSig ℓ Pt)) → Shp t → ℕ
  | .base b, s => sessExcB L G b s
  | .unit, _ | .bool, _ | .tbl _, _ => 0
  | .nat, s => bits (show ℕ from s) - Nb
  | .opt t, s => sessExc L G Nb K t s
  | .prod t u, s | .sum t u, s => sessExc L G Nb K t s.1 + sessExc L G Nb K u s.2
  | .list t, s => ((show ℕ from s.1) - K) + sessExc L G Nb K t s.2

private theorem blob_le_of_exc_zero (L n w s1 s2 : ℕ) (hw : 0 < w)
    (hb : (n + w - 1) / w ≤ s1) (he : 9 * n + 1 ≤ s2)
    (hx : min (w * s1 - L) (s2 - (9 * L + 1)) = 0) : n ≤ L := by
  have h1 := len_le_blocks n w hw
  have h2 := Nat.mul_le_mul_left w hb
  rcases Nat.min_eq_zero_iff.mp hx with h | h <;> omega

/-- Zero excess and `Sat (aEnc ℓ Pt)` yield `Ty.LeafLe (sessLeaf ℓ L G) Nb K`. -/
theorem sessLeafLe_of_sat {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (L G Nb K : ℕ) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (s : Shp t) (v : t.denote),
      Sat (aEnc ℓ Pt) t s v → sessExc L G Nb K t s = 0 →
        Ty.LeafLe (sessLeaf ℓ L G) Nb K t v
  | .base b, s, v, hv, hx => by
      cases b with
      | pbytes w =>
          have he := hv.2; rw [aEnc_pbytes_length] at he
          exact blob_le_of_exc_zero L v.length w s.1 s.2 w.pos hv.1 he hx
      | bytes w =>
          have he := hv.2; rw [aEnc_bytes_length] at he
          exact blob_le_of_exc_zero L v.length w s.1 s.2 w.pos hv.1 he hx
      | ghostSt =>
          have h1 := ghostStIo_le v (le_refl _)
          have h2 : ReductionDsl.ghostStBlocks v ≤ s.1 := hv.1
          have h3 := Nat.pow_le_pow_left (Nat.add_le_add_right h2 1) 3
          have h4 : 64 * (s.1 + 1) ^ 3 - G = 0 := hx
          show ReductionDsl.ghostStIo v ≤ G; omega
      | binSt =>
          have h1 := binStIo_le v (le_refl _)
          have h2 : ReductionDsl.binStBlocks v ≤ s.1 := hv.1
          have h3 := Nat.pow_le_pow_left (Nat.add_le_add_right h2 1) 2
          have h4 : 8 * (s.1 + 1) ^ 2 - G = 0 := hx
          show ReductionDsl.binStIo v ≤ G; omega
      | pu32 | u8 | u32 | u64 | bv128 | bv256 | bv512 | fin _ | pk | idKey | plain | pt => trivial
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .tbl _, _, _, _, _ => trivial
  | .nat, s, n, hv, hx => by
      have h1 := bits_mono (a := n) (b := s) hv
      have h2 : bits s - Nb = 0 := hx
      show bits n ≤ Nb; omega
  | .opt _, _, none, _, _ => trivial
  | .opt t, s, some a, hv, hx => sessLeafLe_of_sat L G Nb K t s a hv hx
  | .prod t u, s, v, hv, hx => by
      have hx' : sessExc L G Nb K t s.1 + sessExc L G Nb K u s.2 = 0 := hx
      exact ⟨sessLeafLe_of_sat L G Nb K t s.1 v.1 hv.1 (by omega),
             sessLeafLe_of_sat L G Nb K u s.2 v.2 hv.2 (by omega)⟩
  | .sum t u, s, .inl a, hv, hx => by
      have hx' : sessExc L G Nb K t s.1 + sessExc L G Nb K u s.2 = 0 := hx
      exact sessLeafLe_of_sat L G Nb K t s.1 a hv (by omega)
  | .sum t u, s, .inr b, hv, hx => by
      have hx' : sessExc L G Nb K t s.1 + sessExc L G Nb K u s.2 = 0 := hx
      exact sessLeafLe_of_sat L G Nb K u s.2 b hv (by omega)
  | .list t, s, l, hv, hx => by
      have hx' : ((show ℕ from s.1) - K) + sessExc L G Nb K t s.2 = 0 := hx
      have hl : l.length ≤ (show ℕ from s.1) := hv.1
      exact ⟨by omega, fun x hx => sessLeafLe_of_sat L G Nb K t s.2 x (hv.2 x hx) (by omega)⟩

/-- **`min`-gated per-call excess** on `atomicSessionOps`: `.bytesEq` and `.pbytesEq` charge only
`min` of the two operands' excesses (matching `CompMFTable.compSz`), while all other operators
charge `sessExc dom + sessExc cod`. -/
@[expose] def sessCallExc {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (L G Nb K : ℕ)
    (H : OpHooks (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
    (o : (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).Op)
    (s : Shp ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).dom o)) : ℕ :=
  match o, s with
  | .inl (.inl (.inl (.inl (.bytesEq m₁ m₂)))), s' =>
      min (sessExcB L G (.bytes m₁) (show (ℕ × ℕ) × (ℕ × ℕ) from s').1)
          (sessExcB L G (.bytes m₂) (show (ℕ × ℕ) × (ℕ × ℕ) from s').2)
  | .inl (.inl (.inl (.inl (.pbytesEq m₁ m₂)))), s' =>
      min (sessExcB L G (.pbytes m₁) (show (ℕ × ℕ) × (ℕ × ℕ) from s').1)
          (sessExcB L G (.pbytes m₂) (show (ℕ × ℕ) × (ℕ × ℕ) from s').2)
  | o', s' =>
      sessExc L G Nb K _ s' + sessExc L G Nb K _ (H.opShp o' s')

/-- Gated `OpHooks` adding `2 ^ w * sessCallExc` to `opIo`. -/
@[expose] def sessGateHooks {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w L G Nb K : ℕ)
    (H : OpHooks (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) :
    OpHooks (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) where
  opShp := H.opShp
  opIo o s := H.opIo o s + 2 ^ w * sessCallExc L G Nb K H o s

theorem sessGateHooks_sound {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w L G Nb K : ℕ)
    (H : OpHooks (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
    (hH : H.Sound (aEnc ℓ Pt)) :
    (sessGateHooks w L G Nb K H).Sound (aEnc ℓ Pt) :=
  fun o s x hx =>
    let ⟨h1, h2⟩ := hH o s x hx
    ⟨h1, h2.trans (Nat.le_add_right _ _)⟩

/-- Static per-operator fuel charge `1377 * (cost o + opCapL o)` on `atomicSessionOps`. -/
@[expose] def sessCw (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K_ml : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (L G Nb K : ℕ)
    (o : (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).Op) : ℕ :=
  let O := atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam
  1377 * (O.cost o + opCapL O (sessLeafCap ℓ L G) Nb K o)

private theorem sessCallExc_zero_of_fits {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w L G Nb K : ℕ) (hw : 0 < w)
    (H : OpHooks (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
    (o : (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).Op)
    (s : Shp ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).dom o))
    (hf : Fits w (opFitsK * w * ((sessGateHooks w L G Nb K H).opIo o s + 1))) :
    sessCallExc L G Nb K H o s = 0 := by
  have hf' : opFitsK * w * (H.opIo o s + 2 ^ w * sessCallExc L G Nb K H o s + 1) < 2 ^ w := hf
  have hk : 1 ≤ opFitsK * w := Nat.mul_pos (by decide) hw
  rcases Nat.eq_zero_or_pos (sessCallExc L G Nb K H o s) with h0 | hpos
  · exact h0
  · exfalso
    have h1 : 2 ^ w ≤ 2 ^ w * sessCallExc L G Nb K H o s := Nat.le_mul_of_pos_right _ hpos
    have h2 : H.opIo o s + 2 ^ w * sessCallExc L G Nb K H o s + 1 ≤
        opFitsK * w * (H.opIo o s + 2 ^ w * sessCallExc L G Nb K H o s + 1) :=
      Nat.le_mul_of_pos_left _ hk
    omega

/-- Any gated operator call at `64 ≤ w` has `sessDynKit` site weight bounded by `sessCw`. -/
theorem sessOpWeight_le_of_gate {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw64 : 64 ≤ w)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (L G Nb K : ℕ)
    (H : OpHooks (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
    (hH : H.Sound (aEnc ℓ Pt))
    (o : (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).Op)
    (s : Shp ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).dom o))
    (x : ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).dom o).denote)
    (hx : Sat (aEnc ℓ Pt) _ s x)
    (hf : Fits w (opFitsK * w * ((sessGateHooks w L G Nb K H).opIo o s + 1))) :
    1377 * (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).cost o +
      1377 * sessPureOpSz ℓ Pt (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w o x ≤
      sessCw ℓ Pt C K_ml Dh encPt encT decT lam L G Nb K o := by
  have hex := sessCallExc_zero_of_fits w L G Nb K (by omega) H o s hf
  rcases o with (((p | o₂) | o₃) | o₄) | o₅
  · cases p with
    | bytesEq m₁ m₂ =>
        rcases x with ⟨a, b⟩
        dsimp only [sessCallExc] at hex
        have hminL : min a.length b.length ≤ L := by
          rcases Nat.min_eq_zero_iff.mp hex with h1 | h2
          · have ha := hx.1.2; rw [aEnc_bytes_length] at ha
            have := blob_le_of_exc_zero L a.length m₁ s.1.1 s.1.2 m₁.pos hx.1.1 ha h1
            exact (Nat.min_le_left _ _).trans this
          · have hb := hx.2.2; rw [aEnc_bytes_length] at hb
            have := blob_le_of_exc_zero L b.length m₂ s.2.1 s.2.2 m₂.pos hx.2.1 hb h2
            exact (Nat.min_le_right _ _).trans this
        have hdiv : min a.length b.length / w + 1 ≤ (L + 31) / 32 + 1 := by
          have h1 : min a.length b.length / w ≤ L / w := Nat.div_le_div_right hminL
          have h2 : L / w ≤ L / 64 := Nat.div_le_div_left hw64 (by norm_num)
          have h3 : L / 64 ≤ (L + 31) / 32 :=
            (Nat.div_le_div_left (by norm_num : 32 ≤ 64) (by norm_num)).trans
              (Nat.div_le_div_right (by omega))
          omega
        change 1377 * _ + 1377 * (min a.length b.length / w + 1) ≤
          1377 * (_ + (((L + 31) / 32 + 1 + ((L + 31) / 32 + 1) + 1) + 1))
        omega
    | pbytesEq m₁ m₂ =>
        rcases x with ⟨a, b⟩
        dsimp only [sessCallExc] at hex
        have hminL : min a.length b.length ≤ L := by
          rcases Nat.min_eq_zero_iff.mp hex with h1 | h2
          · have ha := hx.1.2; rw [aEnc_pbytes_length] at ha
            have := blob_le_of_exc_zero L a.length m₁ s.1.1 s.1.2 m₁.pos hx.1.1 ha h1
            exact (Nat.min_le_left _ _).trans this
          · have hb := hx.2.2; rw [aEnc_pbytes_length] at hb
            have := blob_le_of_exc_zero L b.length m₂ s.2.1 s.2.2 m₂.pos hx.2.1 hb h2
            exact (Nat.min_le_right _ _).trans this
        have hdiv : min a.length b.length / w + 1 ≤ (L + 31) / 32 + 1 := by
          have h1 : min a.length b.length / w ≤ L / w := Nat.div_le_div_right hminL
          have h2 : L / w ≤ L / 64 := Nat.div_le_div_left hw64 (by norm_num)
          have h3 : L / 64 ≤ (L + 31) / 32 :=
            (Nat.div_le_div_left (by norm_num : 32 ≤ 64) (by norm_num)).trans
              (Nat.div_le_div_right (by omega))
          omega
        change 1377 * _ + 1377 * (min a.length b.length / w + 1) ≤
          1377 * (_ + (((L + 31) / 32 + 1 + ((L + 31) / 32 + 1) + 1) + 1))
        omega
    | _ =>
        dsimp only [sessCallExc] at hex
        have hCall : CallLe (O := atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)
            (sessLeaf ℓ L G) Nb K (.inl (.inl (.inl (.inl _)))) x :=
          ⟨sessLeafLe_of_sat L G Nb K _ s x hx (by omega),
           sessLeafLe_of_sat L G Nb K _ _ _ (hH _ s x hx).1 (by omega)⟩
        have hio := ioW_le_opCapL (O := atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)
          (sessLeaf_io_le ℓ L G) _ x hCall
        have hsz := Fig8AstOps.sessPureOpSz_le_ioW (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hw64 _ x
        dsimp only [sessCw]; omega
  all_goals
    change 1377 * _ + 1377 * 0 ≤ _
    dsimp only [sessCw]; omega

/-- Static `SiteW` induced by `(L, G, Nb, K)` and query-extra caps `wq` on `sessDynKit`. -/
@[expose] def sessBigL {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι : Type} {T : OracleSpec ι}
    (I : Iface (atomicSig ℓ Pt) T)
    (C : Crypto) (K_ml : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (L G Nb K : ℕ) (wq : I.Tag → ℕ) :
    SiteW (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) I :=
  bigW (sessCw ℓ Pt C K_ml Dh encPt encT decT lam L G Nb K) (fun _ => 6) wq

/-- **Static `dynX` bound on `sessDynKit` from `SOKD` at `sessGateHooks w L G Nb K H`.** -/
theorem dynX_sess_le_of_sokd {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (M : RAMMacros)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (L G Nb K : ℕ)
    (wq : (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I).Tag → ℕ)
    (H : OpHooks (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
    (hH : H.Sound (aEnc ℓ Pt))
    (PG : (t : Ty (atomicSig ℓ Pt)) → Shp t → Prop)
    (hq : ∀ g (sh : Shp ((sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I).dom g)) v,
      Sat (aEnc ℓ Pt) _ sh v → PG _ sh → qc.XQ g v + 6 ≤ wq g)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))) Γ t)
    (ε : AEnv Γ) (U : Shp t)
    (hD : SOKD w (aEnc ℓ Pt) A (sessGateHooks w L G Nb K H) PG ε cm U)
    (ρ : Env Γ) (hρ : EnvSat (aEnc ℓ Pt) ε ρ) :
    dynX A (sessDynKit hw64 hw192 M hfin qc).W cm ρ ≤
      compSum (sessBigL
        (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))
        C K_ml Dh encPt encT decT lam L G Nb K wq) cm := by
  have hH' := sessGateHooks_sound w L G Nb K H hH
  refine dynX_le_compSum_opCharge A (sessDynKit hw64 hw192 M hfin qc).W
    (sessCw ℓ Pt C K_ml Dh encPt encT decT lam L G Nb K) (fun _ => 6) wq
    (fun e ρ => RX w (aEnc ℓ Pt) (sessGateHooks w L G Nb K H) PG e ρ)
    ?_ (fun _ _ _ _ _ => le_rfl) ?_ cm ρ (hD ρ hρ).2
  · intro Γ' t' e ρ' ⟨ε', hε', hok, _⟩
    exact aExpr_calls w (aEnc ℓ Pt) _ hH' _
      (fun o s x hx hf => sessOpWeight_le_of_gate hw64 L G Nb K H hH o s x hx hf) e ε' ρ' hε' hok
  · intro g Γ' e ρ' ⟨ε', hε', hok, hpg⟩
    exact hq g _ _ (aExpr_sound w (aEnc ℓ Pt) _ hH' e ε' ρ' hε' hok).2 hpg

/-- `dynX` upper bound across `Comp.bind c k`, allowing `c` and `k` to use different leaf caps
(e.g. `L_top = O(n + ℓ)` on a top-level wire parse prefix `c` and `L_loop = O(ℓ)` inside `k`). -/
theorem dynX_bind_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S)} {a b : Ty S}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ)
    {Bc Bk : ℕ}
    (hc : dynX A W c ρ ≤ Bc)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), dynX A W k (.cons x ρ) ≤ Bk) :
    dynX A W (.bind c k) ρ ≤ Bc + Bk := by
  dsimp only [dynX]
  refine Nat.add_le_add hc ?_
  by_cases hne : (gsupp I A (wireEval c ρ)).Nonempty
  · exact csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hk x hx)
  · have hemp : gsupp I A (wireEval c ρ) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [hemp]

/-- `dynX` upper bound across `Comp.caseSum e l r`. -/
theorem dynX_caseSum_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S)} {a b t : Ty S}
    (e : Expr O Γ (.sum a b)) (l : Comp O I (a :: Γ) t) (r : Comp O I (b :: Γ) t) (ρ : Env Γ)
    {Be Bbody : ℕ}
    (he : Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork W.f e ρ ≤ Be)
    (hl : ∀ va, e.eval ρ = .inl va → dynX A W l (.cons va ρ) ≤ Bbody)
    (hr : ∀ vb, e.eval ρ = .inr vb → dynX A W r (.cons vb ρ) ≤ Bbody) :
    dynX A W (.caseSum e l r) ρ ≤ Be + Bbody := by
  dsimp only [dynX]
  refine Nat.add_le_add he ?_
  cases hx : e.eval ρ with
  | inl va => exact hl va hx
  | inr vb => exact hr vb hx

/-- `dynX` upper bound across `Comp.caseOpt e n s`. -/
theorem dynX_caseOpt_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S)} {a t : Ty S}
    (e : Expr O Γ (.opt a)) (n : Comp O I Γ t) (s : Comp O I (a :: Γ) t) (ρ : Env Γ)
    {Be Bbody : ℕ}
    (he : Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork W.f e ρ ≤ Be)
    (hn : e.eval ρ = none → dynX A W n ρ ≤ Bbody)
    (hs : ∀ va, e.eval ρ = some va → dynX A W s (.cons va ρ) ≤ Bbody) :
    dynX A W (.caseOpt e n s) ρ ≤ Be + Bbody := by
  dsimp only [dynX]
  refine Nat.add_le_add he ?_
  cases hx : e.eval ρ with
  | none => exact hn hx
  | some va => exact hs va hx

/-- `dynX` upper bound across `Comp.ite b c d`. -/
theorem dynX_ite_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S)} {t : Ty S}
    (b : Expr O Γ .bool) (c d : Comp O I Γ t) (ρ : Env Γ)
    {Bb Bbody : ℕ}
    (hb : Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork W.f b ρ ≤ Bb)
    (hc : b.eval ρ = true → dynX A W c ρ ≤ Bbody)
    (hd : b.eval ρ = false → dynX A W d ρ ≤ Bbody) :
    dynX A W (.ite b c d) ρ ≤ Bb + Bbody := by
  dsimp only [dynX]
  refine Nat.add_le_add hb ?_
  cases hx : b.eval ρ
  · exact hd hx
  · exact hc hx

end MinGateAndDynX

end Computational.Proofs.WordRAM.Session.SessLiftSOK
