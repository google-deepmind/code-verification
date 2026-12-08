/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
import Computational.Proofs.ReductionDsl.AtomicSizeHonest

/-!
# Size Honesty and Codec Roundtrips for `AtomicOps` and `TargetCodecs`

**Checked by Lean.** Proves `SampSizeHonest` and `OpsSizeHonest` for the base, cryptographic, and
composed DSL operation tables (`atomicAdapterOps`, `atomicFsOps`, `atomicFig8Ops`,
`atomicSessionOps`, `atomicE2EOps`) together with response-codec roundtrips for `pqKeyIndCodec`.
-/

public section

set_option autoImplicit false

namespace ReductionDsl

open List Option Bool Prod Sum Fin OracleSpec OracleComp
open CryptoVerification CryptoVerification.E2E CryptoVerification.LibsignalProtoCodec
open CryptoGames
open Ratchet LibsignalInst LibsignalSession LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM CKA
open Computational.Proofs.ReductionDsl.AtomicSizeHonest (opsSizeHonest_sum
  fits_pbytes_take fits_bytes_take fits_bytes_of_len fits_bytes_take48000 fits_bytes_take64000
  fits_spqrParamsToV fits_spqrDirToV_of_bound)

/-! ## Re-exported base size-honesty lemmas (canonical proofs in `AtomicSizeHonest`) -/

theorem blocks_pbytes_le_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (x : SignalPqxdh.Bytes) (M : ℕ) :
    AtomicSort.blocks ℓ Pt (.pbytes w) x ≤ M ↔ x.length ≤ M * w :=
  Computational.Proofs.ReductionDsl.AtomicSizeHonest.blocks_pbytes_le_iff ℓ Pt w x M

theorem fits_pbytes_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (M : ℕ) (x : SignalPqxdh.Bytes) :
    (PB (ℓ := ℓ) (Pt := Pt) w).Fits M x ↔ x.length ≤ M * w :=
  Computational.Proofs.ReductionDsl.AtomicSizeHonest.fits_pbytes_iff ℓ Pt w M x

theorem blocks_bytes_le_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (x : Bytes) (M : ℕ) :
    AtomicSort.blocks ℓ Pt (.bytes w) x ≤ M ↔ x.length ≤ M * w :=
  Computational.Proofs.ReductionDsl.AtomicSizeHonest.blocks_bytes_le_iff ℓ Pt w x M

theorem fits_bytes_iff (ℓ : ℕ) (Pt : Type) (w : ℕ+) (M : ℕ) (x : Bytes) :
    (B (ℓ := ℓ) (Pt := Pt) w).Fits M x ↔ x.length ≤ M * w :=
  Computational.Proofs.ReductionDsl.AtomicSizeHonest.fits_bytes_iff ℓ Pt w M x

theorem pbVarint_length_le_bits (n : ℕ) : (SignalPqxdh.pbVarint n).length ≤ bits n + 1 :=
  Computational.Proofs.ReductionDsl.AtomicSizeHonest.pbVarint_length_le_bits n

theorem splitSpqrPrev_fst_length_le :
    ∀ (fuel : ℕ) (bs : Bytes), (splitSpqrPrev fuel bs).1.length ≤ fuel :=
  Computational.Proofs.ReductionDsl.AtomicSizeHonest.splitSpqrPrev_fst_length_le

theorem splitSpqrPrev_snd_length_le :
    ∀ (fuel : ℕ) (bs : Bytes), (splitSpqrPrev fuel bs).2.length ≤ 35 :=
  Computational.Proofs.ReductionDsl.AtomicSizeHonest.splitSpqrPrev_snd_length_le

theorem splitSpqrPrev_fst_length_le_div36 :
    ∀ (fuel : ℕ) (bs : Bytes), (splitSpqrPrev fuel bs).1.length ≤ bs.length / 36 :=
  Computational.Proofs.ReductionDsl.AtomicSizeHonest.splitSpqrPrev_fst_length_le_div36

theorem joinSpqrPrev_length_le (entries : List (BitVec 32 × BitVec 256)) (tail : Bytes) :
    (joinSpqrPrev entries tail).length ≤ 36 * entries.length + 35 :=
  Computational.Proofs.ReductionDsl.AtomicSizeHonest.joinSpqrPrev_length_le entries tail

@[simp] theorem atomicBaseSamplers_sDom_eq_unit (ℓ : ℕ) (Pt : Type)
    (s : (atomicBaseSamplers ℓ Pt).Samp) :
    (atomicBaseSamplers ℓ Pt).sDom s = .unit := rfl

theorem atomicBaseSamplers_sizeHonest (ℓ : ℕ) (Pt : Type) :
    SampSizeHonest (atomicBaseSamplers ℓ Pt) :=
  Computational.Proofs.ReductionDsl.AtomicSizeHonest.atomicBaseSamplers_sizeHonest ℓ Pt

@[simp] theorem atomicSamplers_sDom_eq_unit (ℓ : ℕ) (Pt : Type) [SampleableType Pt]
    (s : (atomicSamplers ℓ Pt).Samp) :
    (atomicSamplers ℓ Pt).sDom s = .unit := rfl

theorem atomicSamplers_sizeHonest (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    SampSizeHonest (atomicSamplers ℓ Pt) :=
  Computational.Proofs.ReductionDsl.AtomicSizeHonest.atomicSamplers_sizeHonest ℓ Pt

theorem atomicPureOps_sizeHonest (ℓ : ℕ) (Pt : Type) : OpsSizeHonest (atomicPureOps ℓ Pt) :=
  Computational.Proofs.ReductionDsl.AtomicSizeHonest.atomicPureOps_sizeHonest ℓ Pt

theorem atomicCurveCheckOps_sizeHonest (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicCurveCheckOps ℓ decT encT) := by
  intro o _ _ _
  cases o <;> trivial

theorem atomicPtEncOps_sizeHonest (ℓ : ℕ) {Pt : Type} (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicPtEncOps ℓ encT) := by
  intro o _ M _
  cases o
  dsimp only [atomicPtEncOps, Ty.Fits, AtomicSort.blocks]
  omega

theorem atomicPtDecOps_sizeHonest (ℓ : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) :
    OpsSizeHonest (atomicPtDecOps ℓ decT) := by
  intro o x M _
  cases o
  dsimp only [atomicPtDecOps]
  rcases decT x with _ | _
  · trivial
  · dsimp only [Ty.Fits, AtomicSort.blocks]; omega

/-! ## Cryptographic and composed operation table size honesty -/

theorem atomicSymOps_sizeHonest (ℓ : ℕ) (Pt : Type) (C : Crypto) :
    OpsSizeHonest (atomicSymOps ℓ Pt C) := by
  intro o x M _
  cases o with
  | sessionKeyPairGen | deriveMsgKeys | hmacSha256Op _ | aes256EncBlock | aes256DecBlock =>
    dsimp only [atomicSymOps, AtomicSymOp.cod, AtomicSymOp.eval, AtomicSymOp.cost,
      Ty.Fits, AtomicSort.blocks]
    omega
  | sessionRootCreateChain =>
    dsimp only [atomicSymOps, AtomicSymOp.cod, AtomicSymOp.eval, AtomicSymOp.cost]
    rcases LibsignalSession.rootCreateChain C x.1 x.2.1
        ⟨Ratchet.keyToBytesVec32 x.2.2⟩ with _ | ⟨_, _⟩
    · trivial
    · dsimp only [Ty.Fits, AtomicSort.blocks]; omega
  | chainStep =>
    dsimp only [atomicSymOps, AtomicSymOp.cod, AtomicSymOp.eval, AtomicSymOp.cost]
    rcases LibsignalSession.ChainKey.nextChainKey C.F { key := x.1, index := x.2 } with _ | _
    · trivial
    · dsimp only [Ty.Fits, AtomicSort.blocks]; omega
  | aes256CbcEnc =>
    dsimp only [atomicSymOps, AtomicSymOp.cod, AtomicSymOp.eval, AtomicSymOp.cost]
    exact fits_bytes_take ℓ Pt 32 (K := ℓ / 32 + 2) (by omega) _
  | aes256CbcDec =>
    dsimp only [atomicSymOps, AtomicSymOp.cod, AtomicSymOp.eval, AtomicSymOp.cost]
    rcases aesCbcDecrypt C.D x.1 x.2.1 x.2.2 with _ | _
    · trivial
    · dsimp only [Option.map, Ty.Fits, AtomicSort.blocks]; omega
  | signalMsgEncode =>
    dsimp only [atomicSymOps, AtomicSymOp.cod, AtomicSymOp.eval, AtomicSymOp.cost]
    exact fits_bytes_take ℓ Pt 32 (K := 2 * (ℓ / 32) + 24) (by omega) _
  | signalMsgVerifyMac =>
    trivial

theorem atomicGroupOps_sizeHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (lam : Pt := 0) :
    OpsSizeHonest (atomicGroupOps ℓ Pt C Dh encPt lam) := by
  intro o x M _
  cases o with
  | ptBase | ptLam | ptDh | extractPrfTag | rootExpandPrg =>
    dsimp only [atomicGroupOps, AtomicGroupOp.cod, AtomicGroupOp.eval, AtomicGroupOp.cost,
      Ty.Fits, AtomicSort.blocks]
    omega
  | ptEncBytes =>
    dsimp only [atomicGroupOps, AtomicGroupOp.cod, AtomicGroupOp.eval, AtomicGroupOp.cost]
    exact fits_bytes_take ℓ Pt 32 (K := 1) (by omega) (encPt x)
  | ptIsZero | ptEq =>
    trivial

private theorem linksFromPb_prev_bound {ℓ : ℕ} {Pt : Type} {M : ℕ} :
    ∀ {pbs : List ((spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote)}
      {links : List LibsignalSpqrV1.ChainEpoch},
      (∀ p ∈ pbs, (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).Fits M p) →
      LibsignalSpqrV1.Chain.linksFromPb
        (pbs.map fun (s?, r?) =>
          ({ send := s?.map spqrDirOfV, recv := r?.map spqrDirOfV } :
            LibsignalSpqrV1.ChainEpochPB)) = .ok links →
      ∀ lk ∈ links,
        lk.send.prev.data.length ≤ 36 * M + 35 ∧ lk.recv.prev.data.length ≤ 36 * M + 35
  | [], _, _, hok, lk, hlk => by
    simp [LibsignalSpqrV1.Chain.linksFromPb] at hok
    subst hok; simp at hlk
  | (s?, r?) :: rest, _, hpbs, hok, lk, hlk => by
    simp only [List.map_cons, LibsignalSpqrV1.Chain.linksFromPb] at hok
    rcases s? with _ | sv
    · simp [Bind.bind, Except.bind] at hok
    · rcases r? with _ | rv
      · rcases heq : LibsignalSpqrV1.ChainEpochDirection.fromPb (spqrDirOfV sv) with _ | _ <;>
          simp [heq, Bind.bind, Except.bind] at hok
      · simp only [Option.map_some, Bind.bind, Except.bind, Pure.pure, Except.pure] at hok
        rcases hs : LibsignalSpqrV1.ChainEpochDirection.fromPb (spqrDirOfV sv) with _ | sendCed
        · rw [hs] at hok; simp at hok
        · rw [hs] at hok; dsimp only at hok
          rcases hr : LibsignalSpqrV1.ChainEpochDirection.fromPb (spqrDirOfV rv) with _ | recvCed
          · rw [hr] at hok; simp at hok
          · rw [hr] at hok; dsimp only at hok
            rcases ht : LibsignalSpqrV1.Chain.linksFromPb
                (rest.map fun (s?, r?) =>
                  { send := s?.map spqrDirOfV, recv := r?.map spqrDirOfV }) with _ | tail
            · rw [ht] at hok; simp at hok
            · rw [ht] at hok; dsimp only at hok
              injection hok with hEq; subst hEq
              rcases List.mem_cons.1 hlk with rfl | hmem
              · have hhead := hpbs (some sv, some rv) List.mem_cons_self
                have hsEq : sendCed.prev.data = (spqrDirOfV sv).prev := by
                  unfold LibsignalSpqrV1.ChainEpochDirection.fromPb at hs
                  split at hs
                  · simp at hs
                  · injection hs with hs'; rw [← hs']
                have hrEq : recvCed.prev.data = (spqrDirOfV rv).prev := by
                  unfold LibsignalSpqrV1.ChainEpochDirection.fromPb at hr
                  split at hr
                  · simp at hr
                  · injection hr with hr'; rw [← hr']
                have hsvLen : sv.2.2.1.length ≤ M := hhead.1.2.2.1.1
                have hrvLen : rv.2.2.1.length ≤ M := hhead.2.2.2.1.1
                have hsJ := joinSpqrPrev_length_le sv.2.2.1 sv.2.2.2
                have hrJ := joinSpqrPrev_length_le rv.2.2.1 rv.2.2.2
                simp only [spqrDirOfV] at hsEq hrEq
                rw [hsEq, hrEq]
                exact ⟨by omega, by omega⟩
              · exact linksFromPb_prev_bound
                  (fun p hp => hpbs p (List.mem_cons_of_mem _ hp)) ht lk hmem

private theorem fits_spqrChainFromVnEval (ℓ : ℕ) (Pt : Type) (M : ℕ) (F : ShaCompress)
    (vn : (spqrVnT (ℓ := ℓ) (Pt := Pt)).denote) :
    (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).Fits (M + 16) (spqrChainFromVnEval F vn) := by
  unfold spqrChainFromVnEval LibsignalSpqrV1.chainFromVersionNegotiation
  rcases LibsignalSpqrV1.Direction.fromI32? (spqrVnOfV vn).direction with _ | _
  · trivial
  · simp only [Bind.bind, Except.bind]
    rcases (spqrVnOfV vn).chainParams with _ | _
    · trivial
    · simp only [LibsignalSpqrV1.Chain.new, LibsignalSpqrV1.Chain.intoPb,
        LibsignalSpqrV1.Chain.cedForDirection, LibsignalSpqrV1.ChainEpochDirection.new,
        LibsignalSpqrV1.ChainEpochDirection.intoPb, LibsignalSpqrV1.KeyHistory.new]
      have h1 : 1 ≤ M + 16 := by omega
      have h2 : 2 ≤ M + 16 := by omega
      dsimp only [spqrChainToV]
      refine ⟨h1, h1, ⟨by simp, ?_⟩, fits_bytes_take ℓ Pt 32 (K := 2) h2 _, h1, ⟨h1, h1⟩⟩
      intro lk hlk
      dsimp only [List.take, List.map] at hlk
      simp only [List.mem_singleton] at hlk
      subst hlk
      have hdir : ∀ nextBytes : Bytes,
          (spqrDirT (ℓ := ℓ) (Pt := Pt)).Fits (M + 16)
            (spqrDirToV { ctr := 0#32, next := nextBytes, prev := [] }) :=
        fun _ => fits_spqrDirToV_of_bound ℓ Pt h2 (by simp [splitSpqrPrev])
      exact ⟨hdir _, hdir _⟩

private theorem fits_spqrChainAddEpochEval (ℓ : ℕ) (Pt : Type) (M : ℕ) (F : ShaCompress)
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) (ep : BitVec 64) (sec : BitVec 256)
    (hch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).Fits M ch) :
    (Ty.prod .bool (.opt (spqrChainT (ℓ := ℓ) (Pt := Pt)))).Fits (M + 24)
      (spqrChainAddEpochEval F ch ep sec) := by
  refine ⟨trivial, ?_⟩
  unfold spqrChainAddEpochEval
  rcases hfrom : LibsignalSpqrV1.Chain.fromPb (spqrChainOfV ch) with _ | c0
  · trivial
  · dsimp only
    rcases hadd : c0.addEpoch (LibsignalSpqrV1.spqrHkdfWith F)
        ⟨ep, HMAC.keyToBytes32 sec⟩ with _ | c1
    · trivial
    · dsimp only
      have hc0Links : ∀ lk ∈ c0.links,
          lk.send.prev.data.length ≤ 36 * M + 35 ∧ lk.recv.prev.data.length ≤ 36 * M + 35 := by
        unfold LibsignalSpqrV1.Chain.fromPb at hfrom
        rcases hd : LibsignalSpqrV1.Direction.fromI32? (spqrChainOfV ch).direction with _ | _
        · rw [hd] at hfrom; simp [Bind.bind, Except.bind] at hfrom
        · rw [hd] at hfrom
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hfrom
          rcases hlinks : LibsignalSpqrV1.Chain.linksFromPb (spqrChainOfV ch).links with _ | _
          · rw [hlinks] at hfrom; simp at hfrom
          · rw [hlinks] at hfrom; dsimp only at hfrom
            rcases hp : (spqrChainOfV ch).params with _ | _
            · rw [hp] at hfrom; simp at hfrom
            · rw [hp] at hfrom; dsimp only at hfrom
              injection hfrom with hc0Eq; subst hc0Eq
              exact linksFromPb_prev_bound hch.2.2.1.2 hlinks
      have hc1Links : ∀ lk ∈ c1.links,
          lk.send.prev.data.length ≤ 36 * M + 35 ∧ lk.recv.prev.data.length ≤ 36 * M + 35 := by
        unfold LibsignalSpqrV1.Chain.addEpoch at hadd
        split at hadd
        · simp at hadd
        · split at hadd
          · simp at hadd
          · injection hadd with hc1Eq; subst hc1Eq
            intro lk hlk
            rcases List.mem_append.1 hlk with hmem | hnew
            · exact hc0Links lk hmem
            · simp only [List.mem_singleton] at hnew
              subst hnew
              simp [LibsignalSpqrV1.Chain.cedForDirection,
                LibsignalSpqrV1.ChainEpochDirection.new, LibsignalSpqrV1.KeyHistory.new]
      have h1 : 1 ≤ M + 24 := by omega
      have h2 : 2 ≤ M + 24 := by omega
      dsimp only [spqrChainToV]
      refine ⟨h1, h1, ⟨?_, ?_⟩, fits_bytes_take ℓ Pt 32 (K := 2) h2 _, h1, ?_⟩
      · simp only [List.length_map]
        exact le_trans (List.length_take_le 4 c1.intoPb.links) (by omega)
      · intro lkV hlkV
        simp only [List.mem_map] at hlkV
        obtain ⟨lkPb, hlkTake, rfl⟩ := hlkV
        have hlkIn := List.mem_of_mem_take hlkTake
        simp only [LibsignalSpqrV1.Chain.intoPb, List.mem_map] at hlkIn
        obtain ⟨lk, hlkMem, rfl⟩ := hlkIn
        obtain ⟨hsLen, hrLen⟩ := hc1Links lk hlkMem
        have hsDiv : (splitSpqrPrev 2201 lk.send.intoPb.prev).1.length ≤ M + 24 := by
          have h1 := splitSpqrPrev_fst_length_le_div36 2201 lk.send.intoPb.prev
          simp only [LibsignalSpqrV1.ChainEpochDirection.intoPb] at h1 ⊢
          omega
        have hrDiv : (splitSpqrPrev 2201 lk.recv.intoPb.prev).1.length ≤ M + 24 := by
          have h1 := splitSpqrPrev_fst_length_le_div36 2201 lk.recv.intoPb.prev
          simp only [LibsignalSpqrV1.ChainEpochDirection.intoPb] at h1 ⊢
          omega
        exact ⟨fits_spqrDirToV_of_bound ℓ Pt h2 hsDiv, fits_spqrDirToV_of_bound ℓ Pt h2 hrDiv⟩
      · rcases c1.intoPb.params with _ | p
        · trivial
        · exact fits_spqrParamsToV ℓ Pt h1 p

theorem atomicSpqrKemOps_sizeHonest (ℓ : ℕ) (Pt : Type) (C : Crypto)
    (K : LibsignalSpqrV1.MlKem) :
    OpsSizeHonest (atomicSpqrKemOps ℓ Pt C K) := by
  intro o x M hx
  cases o with
  | spqrV1InitOp =>
    dsimp only [atomicSpqrKemOps, AtomicSpqrKemOp.cod, AtomicSpqrKemOp.eval, AtomicSpqrKemOp.cost]
    exact fits_bytes_take ℓ Pt 32 (K := 16) (by omega) _
  | spqrNegotiateInit =>
    rcases x with ⟨verByte, dirI32, authKey⟩
    dsimp only [atomicSpqrKemOps, AtomicSpqrKemOp.cod, AtomicSpqrKemOp.eval, AtomicSpqrKemOp.cost]
    unfold spqrNegotiateInitEval
    rcases LibsignalSpqrV1.Version.fromU8? verByte with _ | v
    · exact ⟨trivial, trivial⟩
    · dsimp only
      rcases LibsignalSpqrV1.Direction.fromI32? dirI32 with _ | dir
      · exact ⟨trivial, trivial⟩
      · dsimp only
        rcases LibsignalSpqrV1.initInner (LibsignalSpqrV1.spqrDeps C.F K) v dir authKey
            with _ | pb?
        · exact ⟨trivial, trivial⟩
        · dsimp only
          rcases pb? with _ | pb
          · exact ⟨trivial, trivial⟩
          · dsimp only [Option.map]
            exact ⟨trivial, fits_bytes_take48000 ℓ Pt (by omega) pb.encodeRaw⟩
  | spqrBraidSend =>
    rcases x with ⟨v1Raw, coins⟩
    dsimp only [atomicSpqrKemOps, AtomicSpqrKemOp.cod, AtomicSpqrKemOp.eval, AtomicSpqrKemOp.cost]
    unfold spqrBraidSendEval
    rcases LibsignalSpqrV1.V1State.decode v1Raw with _ | pb
    · exact ⟨trivial, trivial⟩
    · dsimp only
      rcases LibsignalSpqrV1.States.from_pb LibsignalSpqrV1.spqrPolyApi
          (LibsignalSpqrV1.spqrAuthApi C.F) pb with ⟨_ | _⟩ | st0
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
      · dsimp only
        rcases st0.send K (LibsignalSpqrV1.coinBytes coins) with ⟨_ | _⟩ | ⟨sOut, _⟩
        · exact ⟨trivial, trivial⟩
        · exact ⟨trivial, trivial⟩
        · dsimp only
          have h1 : 1 ≤ M + 3072 := by omega
          refine ⟨trivial, fits_bytes_take64000 ℓ Pt (by omega) _, h1, ?_, ?_⟩
          · rcases sOut.key with _ | _
            · trivial
            · exact ⟨h1, h1⟩
          · apply fits_bytes_of_len ℓ Pt 64 h1
            unfold spqrMsgPayloadSuffix
            exact List.length_take_le 64 _
  | spqrBraidRecv =>
    rcases x with ⟨v1Raw, msgEpoch, rem⟩
    dsimp only [atomicSpqrKemOps, AtomicSpqrKemOp.cod, AtomicSpqrKemOp.eval, AtomicSpqrKemOp.cost]
    unfold spqrBraidRecvEval
    rcases LibsignalSpqrV1.Message.deserialize LibsignalSpqrV1.spqrPolyApi msgEpoch rem
        with _ | sckaMsg
    · exact ⟨trivial, trivial, trivial⟩
    · dsimp only
      rcases LibsignalSpqrV1.V1State.decode v1Raw with _ | pb
      · exact ⟨trivial, trivial, trivial⟩
      · dsimp only
        rcases LibsignalSpqrV1.States.from_pb LibsignalSpqrV1.spqrPolyApi
            (LibsignalSpqrV1.spqrAuthApi C.F) pb with ⟨_ | _⟩ | st0
        · exact ⟨trivial, trivial, trivial⟩
        · exact ⟨trivial, trivial, trivial⟩
        · dsimp only
          rcases st0.recv K sckaMsg with ⟨_ | _⟩ | rOut
          · exact ⟨trivial, trivial, trivial⟩
          · exact ⟨trivial, trivial, trivial⟩
          · dsimp only
            have h1 : 1 ≤ M + 3072 := by omega
            refine ⟨trivial, trivial, ?_, fits_bytes_take64000 ℓ Pt (by omega) _⟩
            rcases rOut.key with _ | _
            · trivial
            · exact ⟨h1, h1⟩
  | spqrChainFromVn =>
    exact fits_spqrChainFromVnEval ℓ Pt M C.F x
  | spqrChainAddEpoch =>
    rcases x with ⟨ch, ep, sec⟩
    exact fits_spqrChainAddEpochEval ℓ Pt M C.F ch ep sec hx.1
  | spqrChainNextKey =>
    rcases x with ⟨next, ctr⟩
    dsimp only [atomicSpqrKemOps, AtomicSpqrKemOp.cod, AtomicSpqrKemOp.eval, AtomicSpqrKemOp.cost]
    refine ⟨trivial, ?_⟩
    unfold spqrChainNextKeyEval
    rcases LibsignalSpqrV1.ChainEpochDirection.nextKeyInternal
        (LibsignalSpqrV1.spqrHkdfWith C.F) next ctr with _ | ⟨next', _, _, _⟩
    · trivial
    · have h1 : 1 ≤ M + 12 := by omega
      exact ⟨fits_bytes_take ℓ Pt 32 (K := 1) h1 next', h1, h1⟩
  | kem768FromSeed =>
    dsimp only [atomicSpqrKemOps, AtomicSpqrKemOp.cod, AtomicSpqrKemOp.eval, AtomicSpqrKemOp.cost]
    have h1 : 1 ≤ M + 160 := by omega
    exact ⟨fits_bytes_of_len ℓ Pt 64 h1 (by simp),
      fits_bytes_of_len ℓ Pt 1152 h1 (by simp),
      fits_bytes_of_len ℓ Pt 2400 h1 (by simp)⟩
  | kem768Encaps1 =>
    dsimp only [atomicSpqrKemOps, AtomicSpqrKemOp.cod, AtomicSpqrKemOp.eval, AtomicSpqrKemOp.cost]
    rcases K.encaps1 x.1 (Ratchet.keyToBytesVec32 x.2) with _ | ⟨ct1, es, _⟩
    · trivial
    · have h1 : 1 ≤ M + 160 := by omega
      dsimp only [Option.map]
      exact ⟨fits_bytes_of_len ℓ Pt 960 h1 (by simp),
        fits_bytes_of_len ℓ Pt 2080 h1 (by simp), h1⟩
  | kem768Encaps2 =>
    rcases x with ⟨es, ek⟩
    dsimp only [atomicSpqrKemOps, AtomicSpqrKemOp.cod, AtomicSpqrKemOp.eval, AtomicSpqrKemOp.cost]
    split
    · split
      · exact fits_bytes_of_len ℓ Pt 128 (by omega) (by simp)
      · trivial
    · trivial
  | kem768Decaps =>
    rcases x with ⟨dk, ct1, ct2⟩
    dsimp only [atomicSpqrKemOps, AtomicSpqrKemOp.cod, AtomicSpqrKemOp.eval, AtomicSpqrKemOp.cost]
    split
    · split
      · split
        · dsimp only [Ty.Fits, AtomicSort.blocks]; omega
        · trivial
      · trivial
    · trivial
  | kem768ValidPk =>
    trivial

theorem atomicPqxdhOps_sizeHonest (ℓ : ℕ) (Pt : Type) (P : SignalPqxdh.Primitives) :
    OpsSizeHonest (atomicPqxdhOps ℓ Pt P) := by
  intro o x M _
  cases o with
  | x25519 | x25519Base | pow8 | sigPkGen =>
    dsimp only [atomicPqxdhOps, AtomicPqxdhOp.cod, AtomicPqxdhOp.eval, AtomicPqxdhOp.cost]
    exact fits_pbytes_take ℓ Pt 32 (K := 1) (by omega) _
  | sigSign =>
    dsimp only [atomicPqxdhOps, AtomicPqxdhOp.cod, AtomicPqxdhOp.eval, AtomicPqxdhOp.cost]
    exact fits_pbytes_take ℓ Pt 64 (K := 1) (by omega) _
  | kemKeyGen =>
    dsimp only [atomicPqxdhOps, AtomicPqxdhOp.cod, AtomicPqxdhOp.eval, AtomicPqxdhOp.cost]
    have h1 : 1 ≤ M + 160 := by omega
    exact ⟨fits_pbytes_take ℓ Pt 1568 (K := 1) h1 _, fits_pbytes_take ℓ Pt 3168 (K := 1) h1 _⟩
  | kemEncaps =>
    dsimp only [atomicPqxdhOps, AtomicPqxdhOp.cod, AtomicPqxdhOp.eval, AtomicPqxdhOp.cost]
    rcases P.kemEncaps x.1 x.2 with _ | ⟨ss, ct⟩
    · trivial
    · have h1 : 1 ≤ M + 160 := by omega
      exact ⟨fits_pbytes_take ℓ Pt 32 (K := 1) h1 ss, fits_pbytes_take ℓ Pt 1568 (K := 1) h1 ct⟩
  | kemDecaps =>
    dsimp only [atomicPqxdhOps, AtomicPqxdhOp.cod, AtomicPqxdhOp.eval, AtomicPqxdhOp.cost]
    rcases P.kemDecaps x.1 x.2 with _ | ss
    · trivial
    · exact fits_pbytes_take ℓ Pt 32 (K := 1) (by omega) ss
  | hkdfDerive96 =>
    dsimp only [atomicPqxdhOps, AtomicPqxdhOp.cod, AtomicPqxdhOp.eval, AtomicPqxdhOp.cost]
    have h1 : 1 ≤ M + 16 := by omega
    exact ⟨fits_pbytes_take ℓ Pt 32 (K := 1) h1 _,
      fits_pbytes_take ℓ Pt 32 (K := 1) h1 _,
      fits_pbytes_take ℓ Pt 32 (K := 1) h1 _⟩
  | isCanonical | sigVerify =>
    trivial

theorem atomicAdapterOps_sizeHonest (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicAdapterOps ℓ decT encT) :=
  opsSizeHonest_sum (atomicPureOps_sizeHonest ℓ Pt) (atomicCurveCheckOps_sizeHonest ℓ decT encT)

theorem atomicFsOps_sizeHonest (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicFsOps ℓ Pt C encT) :=
  opsSizeHonest_sum (atomicPureOps_sizeHonest ℓ Pt)
    (opsSizeHonest_sum (atomicPtEncOps_sizeHonest ℓ encT) (atomicSymOps_sizeHonest ℓ Pt C))

theorem atomicFig8Ops_sizeHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt := 0) :
    OpsSizeHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) :=
  opsSizeHonest_sum (atomicFsOps_sizeHonest ℓ Pt C encT)
    (atomicGroupOps_sizeHonest ℓ Pt C Dh encPt lam)

theorem atomicSessionOps_sizeHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : LibsignalSpqrV1.MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt := 0) :
    OpsSizeHonest (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  opsSizeHonest_sum
    (opsSizeHonest_sum (atomicFig8Ops_sizeHonest ℓ Pt C Dh encPt encT lam)
      (opsSizeHonest_sum (atomicPtDecOps_sizeHonest ℓ decT)
        (atomicCurveCheckOps_sizeHonest ℓ decT encT)))
    (atomicSpqrKemOps_sizeHonest ℓ Pt C K)

/-- Size honesty of the full end-to-end operation bundle `atomicE2EOps ℓ P C K decT encT`. -/
theorem atomicE2EOps_sizeHonest (ℓ : ℕ) {Pt : Type}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : LibsignalSpqrV1.MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpsSizeHonest (atomicE2EOps ℓ P C K decT encT) :=
  opsSizeHonest_sum (atomicAdapterOps_sizeHonest ℓ decT encT)
    (opsSizeHonest_sum
      (opsSizeHonest_sum (atomicPtEncOps_sizeHonest ℓ encT) (atomicPtDecOps_sizeHonest ℓ decT))
      (opsSizeHonest_sum (atomicSymOps_sizeHonest ℓ Pt C)
        (opsSizeHonest_sum (atomicSpqrKemOps_sizeHonest ℓ Pt C K)
          (atomicPqxdhOps_sizeHonest ℓ Pt P))))

theorem pqAtomicOps_sizeHonest : OpsSizeHonest pqAtomicOps :=
  atomicPureOps_sizeHonest 0 Empty

theorem pqAtomicSamplers_sizeHonest : SampSizeHonest pqAtomicSamplers :=
  atomicBaseSamplers_sizeHonest 0 Empty

/-- Encoding of `SignalPqxdh.KeyIndResponse` into `keyIndRT` (inverse of `keyIndRdec`). -/
@[expose] def pqKeyIndRenc {ℓ : ℕ} {Pt : Type} :
    SignalPqxdh.KeyIndResponse → (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote
  | .noneResp => .inl ()
  | .initPrinResp ik s => .inr (.inl (ik, s))
  | .pkResp pk => .inr (.inr (.inl pk))
  | .corrResp ik s => .inr (.inr (.inr (.inl (ik, s))))
  | .bundleResp b => .inr (.inr (.inr (.inr (.inl (bundleV b)))))
  | .hdrResp h => .inr (.inr (.inr (.inr (.inr (.inl (hdrV h))))))
  | .initUnfreshResp dk h =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inl (drKeyV dk, hdrV h)))))))
  | .acceptFreshResp =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
  | .drKeyResp dk =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (drKeyV dk)))))))))
  | .dhSecretsResp l1 l2 l3 l4 =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (l1, (l2, (l3, l4))))))))))))
  | .spkSkResp sk =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk)))))))))

@[simp] theorem keyIndRdec_pqKeyIndRenc {ℓ : ℕ} {Pt : Type} (r : SignalPqxdh.KeyIndResponse) :
    keyIndRdec (ℓ := ℓ) (Pt := Pt) (pqKeyIndRenc r) = r := by
  cases r <;> rfl

end ReductionDsl
