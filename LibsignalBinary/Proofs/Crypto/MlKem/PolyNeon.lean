/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.ABI.FrameAuto
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemEncaps2Fips -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CryptoV5MlKemPolyNeonDecomp

/-!
# NEON `SIMD128Vector` Polynomial & `EncapsState::to_bytes` Contracts (`LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon`)

Covers the NEON `SIMD128Vector` serialization and polynomial arithmetic layer of `libcrux_ml_kem`
in `GeneratedLean.CryptoAtoms` (`LibsignalBinary`) on ProofLib V5:

1. `EncapsState<3, SIMD128Vector>::to_bytes` (via `GeneratedLean.VDec.CryptoV5MlKemPolyNeonDecomp`):
   - `encapsState_to_bytes_short_atom_ok` (`0-sorry` proof of the `< 2080`-byte error branch
     returning `w0 = 1`),
   - `encapsState_to_bytes_atom_ok` & `encapsState_to_bytes_sym_ok` (`2080`-byte identity copy
     returning `w0 = 0xff`),
   - pure bridge to `Layer0.EncapsStateToBytes.encapsStateBytes`.
2. Pure FIPS 203 NEON polynomial bridges (`EsWellFormed`, `mlkem768Encaps2Fips`,
   `esWellFormed_of_encaps1`, and `mlkem768Incremental.encaps2` equivalence).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon

open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac AbiSpec AbiCallOk SepProp ptsTo ptsToUninit emp
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly mlkem768Encaps2List mlkem768Incremental
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes (
  encapsStateBytes encapsStateBytes_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemEncaps2Fips (
  EsWellFormed mlkem768Encaps2Fips esWellFormed_of_encaps1
  mlkem768Encaps2List_eq_fips_of_esWellFormed
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  mlkem768Incremental_encaps2_toList
)
open ProofLib.V4 (V4Fn BlockId VarId Op Val envGet envGetList)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch)
open ProofLib.Core.V5 (
  MidProg Mem2RegPlan BufMem BufCell BufReaches BufFuncMReaches RegEnv
  promoteFn evalPromotedOps initRegs updateBytes
  checkMem2Reg_empty promoteBlock_ops_empty
  wpProgCall_materialize_uninit wpProgCall_of_bufReaches_noKept wpProgCall_of_pureReaches
  buf_step_pure_val buf_step_load_at buf_step_store_at_eq buf_step_term_br buf_step_term_ret
  evalCorePureOp_bin_add envGetList_cons
)
open ProofLib.Arm64.V5 (
  Arm64ProgLinked arm64ProgLinked_single abiCallOk_of_wpProgCall_gpr
)
open GeneratedLean.VDec.CryptoV5MlKemPolyNeonDecomp (
  cryptoMlKemPolyNeon_ccTable cryptoMlKemPolyNeon_l2 cryptoMlKemPolyNeon_lowerSound
)

/-! ## 1. `EncapsState<3, SIMD128Vector>::to_bytes` (`808` B = `202` Straight-Line Instructions) -/

/-- Symbol name of `EncapsState<3, SIMD128Vector>::to_bytes`. -/
@[expose] def encapsStateToBytesSym : String :=
  "_RNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBb_"

/-- Loaded persistent context for `EncapsState<3, SIMD128Vector>::to_bytes` (`0` relocations). -/
@[expose] def EncapsStateToBytesCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded
    rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom
    pl

instance instSepPersistentEncapsStateToBytesCtx (pl : LinkPlacement) :
    AtomSep.SepPersistent (EncapsStateToBytesCtx pl) := by
  unfold EncapsStateToBytesCtx; infer_instance

/-! ### ProofLib V5 Single-Function `MidProg` & Symbolic 16-Byte Copy Verifier -/

private def polyNeonExt (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty
    (fun _ =>
      pl.atomAddr
        rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom.id)
    cryptoMlKemPolyNeon_ccTable

private def polyNeonProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := cryptoMlKemPolyNeon_l2, cc := 0 }

private theorem polyNeonLinked (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    Arm64ProgLinked onExit (EncapsStateToBytesCtx pl) polyNeonProg (polyNeonExt pl)
      (fun _ => 0) .sysv := by
  refine arm64ProgLinked_single (fun _ _ _ _ _ h => False.elim h) rfl fun envCtx _ _ _ _ => ?_
  exact cryptoMlKemPolyNeon_lowerSound onExit pl (EncapsStateToBytesCtx pl) envCtx
    AtomSep.Entails.rfl
    (AtomSep.Entails.trans (by sep_frame) (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs rfl))

/-- Symbolic values carried through blocks 2–5 of `EncapsState::to_bytes`. -/
private inductive SymVal where
  | ptr (isDst : Bool) (off : Nat)
  | const64 (v : BitVec 64)
  | srcChunk16 (off : Nat)
  deriving DecidableEq

private def SymVal.eval (x0 x1 : BitVec 64) (es : List (BitVec 8)) : SymVal → Val
  | .ptr isDst off => .int .w64 ((if isDst then x1 else x0) + BitVec.ofNat 64 off)
  | .const64 v => .int .w64 v
  | .srcChunk16 off => Val.decodeLE .w128 ((es.drop off).take 16)

private theorem envGet_map_symVal (x0 x1 : BitVec 64) (es : List (BitVec 8))
    {senv : List SymVal} {idx : VarId} {sv : SymVal} (h : senv[idx]? = some sv) :
    envGet (senv.map (SymVal.eval x0 x1 es)) idx = sv.eval x0 x1 es := by
  induction senv generalizing idx with
  | nil => simp at h
  | cons _ _ ih =>
      cases idx with
      | zero => simp at h; subst h; rfl
      | succ n => simp at h; exact ih h

private def evalSymArgs (senv : List SymVal) (vars : List VarId) : Option (List SymVal) :=
  vars.mapM (fun idx => senv[idx]?)

private theorem envGetList_map_symVal (x0 x1 : BitVec 64) (es : List (BitVec 8))
    {senv : List SymVal} {vars : List VarId} {svs : List SymVal}
    (h : evalSymArgs senv vars = some svs) :
    envGetList (senv.map (SymVal.eval x0 x1 es)) vars = svs.map (SymVal.eval x0 x1 es) := by
  induction vars generalizing svs with
  | nil => simp [evalSymArgs, envGetList] at h ⊢; subst h; rfl
  | cons v rest ih =>
      simp only [evalSymArgs, List.mapM_cons, bind, pure, Option.bind] at h
      cases hv : senv[v]? with
      | none => simp [hv] at h
      | some sv =>
          simp only [hv] at h
          cases hr : rest.mapM (fun idx => senv[idx]?) with
          | none => simp [hr] at h
          | some svRest =>
              simp only [hr, Option.some.injEq] at h; subst h
              rw [envGetList_cons, List.map_cons, envGet_map_symVal x0 x1 es hv, ih hr]

private def ChunksCopied (es bs : List (BitVec 8)) (written : List Nat) : Prop :=
  bs.length = 2080 ∧
  ∀ k ∈ written, k < 130 → ∀ j < 16, bs[16 * k + j]? = es[16 * k + j]?

private theorem updateBytes_length_eq {bs patch : List (BitVec 8)} {off : Nat}
    (h : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  unfold updateBytes; simp only [List.length_append, List.length_take, List.length_drop]; omega

private theorem updateBytes_getElem?_in {bs patch : List (BitVec 8)} {off j : Nat}
    (h : off + patch.length ≤ bs.length) (hj : j < patch.length) :
    (updateBytes bs off patch)[off + j]? = patch[j]? := by
  unfold updateBytes
  have h1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  rw [List.append_assoc, List.getElem?_append_right (by omega), h1, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega)]

private theorem updateBytes_getElem?_out {bs patch : List (BitVec 8)} {off i : Nat}
    (h : off + patch.length ≤ bs.length) (hout : i < off ∨ off + patch.length ≤ i) :
    (updateBytes bs off patch)[i]? = bs[i]? := by
  unfold updateBytes
  have h1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  rw [List.append_assoc]
  rcases hout with hlt | hge
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · rw [List.getElem?_append_right (by omega), h1, List.getElem?_append_right (by omega),
      List.getElem?_drop]
    congr 1; omega

private theorem chunksCopied_updateBytes {es bs : List (BitVec 8)} {written : List Nat} {off : Nat}
    (hes : es.length = 2080) (hc : ChunksCopied es bs written)
    (hmod : off % 16 = 0) (hle : off + 16 ≤ 2080) :
    ChunksCopied es (updateBytes bs off ((es.drop off).take 16)) ((off / 16) :: written) := by
  have hbsLen : bs.length = 2080 := hc.1
  have hpatch : ((es.drop off).take 16).length = 16 := by
    simp only [List.length_take, List.length_drop]; omega
  refine ⟨by rw [updateBytes_length_eq (by omega), hbsLen], fun k hk hkLt j hj => ?_⟩
  by_cases hkeq : k = off / 16
  · subst hkeq
    rw [show 16 * (off / 16) = off by omega, updateBytes_getElem?_in (by omega) (by omega),
      List.getElem?_take_of_lt hj, List.getElem?_drop]
  · have hkOld : k ∈ written := (List.mem_cons.mp hk).resolve_left hkeq
    rw [updateBytes_getElem?_out (by omega) (by rw [hpatch]; omega)]
    exact hc.2 k hkOld hkLt j hj

private theorem chunksCopied_complete {es bs : List (BitVec 8)} {written : List Nat}
    (hes : es.length = 2080) (hc : ChunksCopied es bs written)
    (hall : (List.range 130).all (fun k => written.elem k) = true) :
    bs = es := by
  have hbsLen : bs.length = 2080 := hc.1
  apply List.ext_getElem?; intro i
  by_cases hi : i < 2080
  · have hk : i / 16 < 130 := by omega
    have hmem : i / 16 ∈ written :=
      List.mem_of_elem_eq_true (List.all_eq_true.mp hall (i / 16) (List.mem_range.mpr hk))
    rw [show i = 16 * (i / 16) + i % 16 by omega]
    exact hc.2 (i / 16) hmem hk (i % 16) (by omega)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private def stepCopyOp (senv : List SymVal) (written : List Nat) :
    Op → Option (List SymVal × List Nat)
  | .pure (.const .w64 v) [] => some (.const64 v :: senv, written)
  | .pure (.bin .add .w64) [a, b] =>
      match senv[a]?, senv[b]? with
      | some (.ptr isDst off), some (.const64 k)
      | some (.const64 k), some (.ptr isDst off) =>
          some (.ptr isDst (off + k.toNat) :: senv, written)
      | _, _ => none
  | .load .w128 a =>
      match senv[a]? with
      | some (.ptr false off) =>
          if off + 16 ≤ 2080 then some (.srcChunk16 off :: senv, written) else none
      | _ => none
  | .store .w128 a v =>
      match senv[a]?, senv[v]? with
      | some (.ptr true off), some (.srcChunk16 off') =>
          if off == off' && off % 16 == 0 && off + 16 ≤ 2080 then
            some (senv, (off / 16) :: written)
          else none
      | _, _ => none
  | _ => none

private def stepCopyOps (senv : List SymVal) (written : List Nat) :
    List Op → Option (List SymVal × List Nat)
  | [] => some (senv, written)
  | op :: rest =>
      match stepCopyOp senv written op with
      | some (senv', written') => stepCopyOps senv' written' rest
      | none => none

private def checkCopyChain (fn : V4Fn) :
    Nat → BlockId → List SymVal → List Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, bid, sargs, written =>
      match fn.blocks[bid]? with
      | none => false
      | some blk =>
          match stepCopyOps sargs.reverse written blk.ops with
          | none => false
          | some (senv', written') =>
              match blk.term with
              | .br tgt argVars =>
                  match evalSymArgs senv' argVars with
                  | some nextArgs => checkCopyChain fn fuel tgt nextArgs written'
                  | none => false
              | .ret [rv] =>
                  match senv'[rv]? with
                  | some (.const64 0xff#64) =>
                      (List.range 130).all (fun k => written'.elem k)
                  | _ => false
              | _ => false

private theorem bv64_add_ofNat_toNat (base : BitVec 64) (off : Nat) (k : BitVec 64) :
    base + BitVec.ofNat 64 off + k = base + BitVec.ofNat 64 (off + k.toNat) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_assoc]

private theorem stepCopyOp_sound {α : Type}
    {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {tls x0 x1 : BitVec 64} {dq : Dfrac} {es bs : List (BitVec 8)}
    {senv senv' : List SymVal} {written written' : List Nat}
    {op : Op} {rest : List Op} {regs : RegEnv}
    {k : List Val → RegEnv → ProofLib.Core.V5.FuncM α} {Q : α → BufMem → Prop}
    (hes : es.length = 2080)
    (hc : ChunksCopied es bs written)
    (hstep : stepCopyOp senv written op = some (senv', written'))
    (hcont : ∀ bs', ChunksCopied es bs' written' →
      BufFuncMReaches [.init x0 dq es, .init x1 .full bs']
        (evalPromotedOps symAddr ab tls (rest.map .orig)
          (senv'.map (SymVal.eval x0 x1 es)) regs k) Q) :
    BufFuncMReaches [.init x0 dq es, .init x1 .full bs]
      (evalPromotedOps symAddr ab tls ((op :: rest).map .orig)
        (senv.map (SymVal.eval x0 x1 es)) regs k) Q := by
  cases op with
  | pure pop args =>
      cases pop with
      | const w v =>
          cases w <;> cases args <;> simp [stepCopyOp] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          exact buf_step_pure_val rfl (hcont bs hc)
      | bin bop w =>
          cases bop <;> cases w <;> simp [stepCopyOp] at hstep
          match args with
          | [a, b] =>
              cases ha : senv[a]? <;> cases hb : senv[b]? <;> simp [ha, hb] at hstep
              rename_i sva svb
              cases sva <;> cases svb <;> simp at hstep <;> rcases hstep with ⟨rfl, rfl⟩ <;>
                refine buf_step_pure_val ?_ (hcont bs hc) <;>
                (rw [envGetList_cons, envGetList_cons,
                  show envGetList (senv.map (SymVal.eval x0 x1 es)) [] = [] from rfl,
                  envGet_map_symVal x0 x1 es ha, envGet_map_symVal x0 x1 es hb];
                 simp only [SymVal.eval];
                 first
                   | rw [evalCorePureOp_bin_add, bv64_add_ofNat_toNat]
                   | rw [evalCorePureOp_bin_add, BitVec.add_comm, bv64_add_ofNat_toNat])
          | [] | [_] | _ :: _ :: _ :: _ => simp at hstep
      | _ => simp [stepCopyOp] at hstep
  | load w a =>
      cases w <;> simp [stepCopyOp] at hstep
      cases ha : senv[a]? with
      | none => simp [ha] at hstep
      | some sv =>
          cases sv <;> simp [ha] at hstep
          rename_i isDst off
          cases isDst <;> simp at hstep
          rcases hstep with ⟨hoff, rfl, rfl⟩
          refine buf_step_load_at 0 (c := .init x0 dq es)
            (addr := x0 + BitVec.ofNat 64 off)
            (v := Val.decodeLE .w128 ((es.drop off).take 16))
            (by rw [envGet_map_symVal x0 x1 es ha]; rfl) rfl
            (BufCell.read_init_at x0 dq es off .w128 (by omega)
              (by change off + 16 ≤ es.length; omega))
            (hcont bs hc)
  | store w a v =>
      cases w <;> simp [stepCopyOp] at hstep
      cases ha : senv[a]? <;> cases hv : senv[v]? <;> simp [ha, hv] at hstep
      rename_i sva svv
      cases sva <;> cases svv <;> try simp at hstep
      rename_i isDst off off'
      cases isDst <;> simp at hstep
      rcases hstep with ⟨⟨⟨rfl, hmod⟩, hoff⟩, rfl, rfl⟩
      have hEnc : Val.encodeLE .w128 (Val.decodeLE .w128 ((es.drop off).take 16)) =
          (es.drop off).take 16 :=
        Val.encodeLE_decodeLE .w128
          (by change ((es.drop off).take 16).length = 16; simp only [List.length_take, List.length_drop]; omega)
      let bs' := updateBytes bs off ((es.drop off).take 16)
      refine buf_step_store_at_eq 1 (c := .init x1 .full bs)
        (addr := x1 + BitVec.ofNat 64 off)
        (v := Val.decodeLE .w128 ((es.drop off).take 16))
        (cs' := [.init x1 .full bs'])
        (m' := [.init x0 dq es, .init x1 .full bs'])
        (by rw [envGet_map_symVal x0 x1 es ha]; rfl)
        (by rw [envGet_map_symVal x0 x1 es hv]; rfl)
        rfl ?_ rfl (hcont bs' (chunksCopied_updateBytes hes hc hmod (by omega)))
      have hw := BufCell.write_init_at x1 bs off .w128
        (Val.decodeLE .w128 ((es.drop off).take 16)) (by rw [hc.1]; omega)
        (by change off + 16 ≤ bs.length; rw [hc.1]; omega)
      rw [hEnc] at hw; exact hw
  | _ => simp [stepCopyOp] at hstep

private theorem stepCopyOps_sound {α : Type}
    {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {tls x0 x1 : BitVec 64} {dq : Dfrac} {es : List (BitVec 8)}
    {ops : List Op} {senv senv' : List SymVal} {written written' : List Nat}
    {bs : List (BitVec 8)} {regs : RegEnv}
    {k : List Val → RegEnv → ProofLib.Core.V5.FuncM α} {Q : α → BufMem → Prop}
    (hes : es.length = 2080)
    (hc : ChunksCopied es bs written)
    (hsteps : stepCopyOps senv written ops = some (senv', written'))
    (hcont : ∀ bs', ChunksCopied es bs' written' →
      BufFuncMReaches [.init x0 dq es, .init x1 .full bs']
        (evalPromotedOps symAddr ab tls []
          (senv'.map (SymVal.eval x0 x1 es)) regs k) Q) :
    BufFuncMReaches [.init x0 dq es, .init x1 .full bs]
      (evalPromotedOps symAddr ab tls (ops.map .orig)
        (senv.map (SymVal.eval x0 x1 es)) regs k) Q := by
  induction ops generalizing senv written bs with
  | nil =>
      simp only [stepCopyOps, Option.some.injEq, Prod.mk.injEq] at hsteps
      rcases hsteps with ⟨rfl, rfl⟩; exact hcont bs hc
  | cons op rest ih =>
      simp only [stepCopyOps] at hsteps
      cases h1 : stepCopyOp senv written op with
      | none => simp [h1] at hsteps
      | some st =>
          rcases st with ⟨senv1, written1⟩; simp only [h1] at hsteps
          exact stepCopyOp_sound hes hc h1 fun _ hc1 => ih hc1 hsteps

private theorem checkCopyChain_sound
    {fn : V4Fn} {symAddr : ProofLib.V4.SymId → BitVec 64}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {tls x0 x1 : BitVec 64}
    {dq : Dfrac} {es : List (BitVec 8)}
    (hes : es.length = 2080) :
    ∀ (fuel : Nat) (bid : BlockId) (sargs : List SymVal) (written : List Nat)
      (bs : List (BitVec 8)) (regs : RegEnv),
      ChunksCopied es bs written →
      checkCopyChain fn fuel bid sargs written = true →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls
        (fun out m' =>
          (∃ nrs, out = .ret [.int .w64 0xff#64] nrs) ∧
          m' = [.init x0 dq es, .init x1 .full es])
        bid (sargs.map (SymVal.eval x0 x1 es)) regs
        [.init x0 dq es, .init x1 .full bs]
  | 0, _, _, _, _, _, _, hchk => by simp [checkCopyChain] at hchk
  | fuel + 1, bid, sargs, written, bs, regs, hc, hchk => by
      simp only [checkCopyChain] at hchk
      cases hblk : fn.blocks[bid]? with
      | none => simp [hblk] at hchk
      | some blk =>
          simp only [hblk] at hchk
          cases hops : stepCopyOps sargs.reverse written blk.ops with
          | none => simp [hops] at hchk
          | some st =>
              rcases st with ⟨senv', written'⟩; simp only [hops] at hchk
              refine BufReaches.step_blk_eq hblk
                (promoteBlock_ops_empty Mem2RegPlan.empty bid blk rfl rfl) ?_
              rw [← List.map_reverse]
              refine stepCopyOps_sound hes hc hops fun bs' hc' => ?_
              cases hterm : blk.term with
              | br tgt argVars =>
                  simp only [hterm] at hchk
                  cases hargs : evalSymArgs senv' argVars with
                  | none => simp [hargs] at hchk
                  | some nextArgs =>
                      simp only [hargs] at hchk
                      exact buf_step_term_br (envGetList_map_symVal x0 x1 es hargs)
                        (checkCopyChain_sound hes fuel tgt nextArgs written' bs' regs hc' hchk)
              | ret retVars =>
                  simp only [hterm] at hchk
                  match retVars with
                  | [rv] =>
                      simp only at hchk
                      cases hrv : senv'[rv]? with
                      | none => simp [hrv] at hchk
                      | some sv =>
                          cases sv <;> simp [hrv] at hchk
                          rename_i v
                          by_cases hv : v = 0xff#64
                          · subst hv
                            refine buf_step_term_ret (vs := [.int .w64 0xff#64]) ?_
                              ⟨⟨regs, rfl⟩, by rw [chunksCopied_complete hes hc' hchk]⟩
                            rw [envGetList_cons,
                              show envGetList (senv'.map (SymVal.eval x0 x1 es)) [] = [] from rfl,
                              envGet_map_symVal x0 x1 es hrv]; rfl
                          · simp [hv] at hchk
                  | [] | _ :: _ :: _ => simp at hchk
              | _ => simp [hterm] at hchk

private theorem polyNeon_copyChain_ok :
    checkCopyChain cryptoMlKemPolyNeon_l2 4 2 [.ptr false 0, .ptr true 0] [] = true := by
  decide +kernel

/-! ### Public `AbiSpec` & `AbiCallOk` Contracts -/

/-- Short-output (`output.len < 2080`) AAPCS64 contract for `EncapsState<3, SIMD128Vector>::to_bytes`:
    returns `w0 = 1` (`Err(InvalidInputLength)`) without touching memory. -/
@[expose] def encapsStateToBytesShortSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x2.toNat < 2080⌝
  post := fun _ rb' => ⌜rb'.x0 = 1#64⌝

#derive_abi_frames encapsStateToBytesShortSpec

/-- `0-sorry` verification of the `< 2080`-byte error path of `EncapsState<3, SIMD128Vector>::to_bytes`. -/
theorem encapsState_to_bytes_short_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom.id)
      (EncapsStateToBytesCtx pl)
      encapsStateToBytesShortSpec := by
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 0) (ccId := 0)
    (nArgs := 3) (nRets := 1)
    (polyNeonLinked onExit pl) rfl (Nat.le_refl 0)
    (preFn := fun xs => match xs with | [_, _, x2] => ⌜x2.toNat < 2080⌝ | _ => ⌜False⌝)
    (postFn := fun _ rs => match rs with | [r0] => ⌜r0 = 1#64⌝ | _ => ⌜False⌝)
    (fun _ => AtomSep.Entails.rfl) (fun _ _ => AtomSep.Entails.rfl)
    ?_ (by decide) (by decide)
  intro xs hlen
  match xs, hlen with
  | [x0, x1, x2], _ =>
      dsimp only [List.map]
      refine AtomSep.pure_sepConj_elim_right fun hx2 => ?_
      refine wpProgCall_of_pureReaches (A := arm64V4Arch) (raw := ProofLib.Core.V5.BufRawSem.empty)
        (rets := [.int .w64 1#64])
        Mem2RegPlan.empty (by rfl) rfl (checkMem2Reg_empty _) rfl
        (fun _ _ => ?_) (AtomSep.pure_intro rfl)
      buf_enter; buf_pure 2; buf_branch
      · exfalso; rename_i hge
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
          decide_eq_true_eq] at hge
        omega
      · buf_enter; buf_pure 1; buf_ret; exact ⟨⟨_, rfl⟩, rfl⟩

/-- Valid-output (`2080 ≤ output.len`) AAPCS64 contract for `EncapsState<3, SIMD128Vector>::to_bytes`:
    copies all `2080` bytes from `x0` to `x1` via `32 × ldp/stp q` + `66 × ldr/str q` and returns `w0 = 0xff`. -/
@[expose] def encapsStateToBytesSpec (dq : Dfrac) (esBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜esBytes.length = 2080 ∧ 2080 ≤ rb.x2.toNat⌝ ∗
    ptsTo rb.x0 dq esBytes ∗
    ptsToUninit rb.x1 2080
  post := fun rb rb' =>
    ⌜rb'.x0 = 0xff#64⌝ ∗
    ptsTo rb.x0 dq esBytes ∗
    ptsTo rb.x1 .full esBytes

#derive_abi_frames encapsStateToBytesSpec

theorem encapsState_to_bytes_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (esBytes : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom.id)
      (EncapsStateToBytesCtx pl)
      (encapsStateToBytesSpec dq esBytes) := by
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 0) (ccId := 0)
    (nArgs := 3) (nRets := 1)
    (polyNeonLinked onExit pl) rfl (Nat.le_refl 0)
    (preFn := fun xs => match xs with
      | [x0, x1, x2] =>
          ⌜esBytes.length = 2080 ∧ 2080 ≤ x2.toNat⌝ ∗
          ptsTo x0 dq esBytes ∗
          ptsToUninit x1 2080
      | _ => ⌜False⌝)
    (postFn := fun xs rs => match xs, rs with
      | [x0, x1, _], [r0] =>
          ⌜r0 = 0xff#64⌝ ∗ ptsTo x0 dq esBytes ∗ ptsTo x1 .full esBytes
      | _, _ => ⌜False⌝)
    (fun _ => AtomSep.Entails.rfl) (fun _ _ => AtomSep.Entails.rfl)
    ?_ (by decide) (by decide)
  intro xs hlen
  match xs, hlen with
  | [x0, x1, x2], _ =>
      dsimp only [List.map]
      refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.pure_sepConj_elim_left fun ⟨hesLen, hx2⟩ => ?_)
      refine AtomSep.Entails.trans (by rw [AtomSep.sepConj_comm]; exact AtomSep.Entails.rfl)
        (wpProgCall_materialize_uninit arm64V4Arch .erased polyNeonProg (polyNeonExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o) 0 0
          [.int .w64 x0, .int .w64 x1, .int .w64 x2] _ x1 2080 _ fun bs0 hbs0 => ?_)
      refine AtomSep.Entails.trans ?_
        (wpProgCall_of_bufReaches_noKept (A := arm64V4Arch) (raw := ProofLib.Core.V5.BufRawSem.empty)
          (rets := [.int .w64 0xff#64])
          (m₀ := [.init x0 dq esBytes, .init x1 .full bs0])
          (m₁ := [.init x0 dq esBytes, .init x1 .full esBytes])
          (F := emp)
          Mem2RegPlan.empty (by rfl) rfl (checkMem2Reg_empty _) rfl
          (fun _ _ => ?_) ?_)
      · simp only [ProofLib.Arm64.V4.arm64V4Arch_logic_sepConj,
          ProofLib.Arm64.V4.arm64V4Arch_logic_ptsTo,
          ProofLib.Arm64.V5.interpBufMem_arm64_init, ProofLib.Arm64.V5.interpBufMem_arm64_nil]
        sep_frame
      · buf_enter; buf_pure 2; buf_branch
        · have hargs :
              ([.int .w64 x0, .int .w64 x1] : List Val) =
                ([.ptr false 0, .ptr true 0] : List SymVal).map (SymVal.eval x0 x1 esBytes) := by
            simp [SymVal.eval]
          rw [hargs]
          exact checkCopyChain_sound hesLen 4 2 [.ptr false 0, .ptr true 0] [] bs0
            (initRegs Mem2RegPlan.empty) ⟨hbs0, fun _ h => False.elim (List.not_mem_nil h)⟩
            polyNeon_copyChain_ok
        · exfalso; rename_i hlt
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
            decide_eq_true_eq] at hlt
          omega
      · simp only [ProofLib.Arm64.V4.arm64V4Arch_logic_sepConj,
          ProofLib.Arm64.V5.interpBufMem_arm64_init, ProofLib.Arm64.V5.interpBufMem_arm64_nil]
        exact AtomSep.pure_sepConj_intro_left rfl (by sep_frame)

theorem encapsState_to_bytes_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [AtomSep.SepPersistent ctx]
    (hctx : ctx ⊢ EncapsStateToBytesCtx pl)
    (hsym : pl.symAddr encapsStateToBytesSym =
      pl.atomAddr rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom.id := by decide)
    (dq : Dfrac) (esBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr encapsStateToBytesSym) ctx
      (encapsStateToBytesSpec dq esBytes) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hctx (encapsState_to_bytes_atom_ok onExit pl dq esBytes)

/-! ## 2. Pure Bridges to `Layer0.EncapsStateToBytes` & Textbook FIPS 203 `mlkem768Encaps2Fips` -/

/-- `encapsStateBytes rHat e2 m` always has length `2080` when `m.length = 32`, discharging the
    length precondition of `encapsStateToBytesSpec`. -/
theorem encapsStateBytes_valid_len (rHat : Array Poly) (e2 : Poly) {m : List (BitVec 8)}
    (hm : m.length = 32) :
    (encapsStateBytes rHat e2 m).length = 2080 :=
  encapsStateBytes_length rHat e2 hm

/-- Under `EsWellFormed es.toList`, `mlkem768Incremental.encaps2 es ek` equals the pure textbook
    FIPS 203 `mlkem768Encaps2Fips es.toList ek.toList` byte-for-byte. -/
theorem mlkem768Incremental_encaps2_eq_fips
    (es : List.Vector (BitVec 8) 2080) (ek : List.Vector (BitVec 8) 1152)
    (hwf : EsWellFormed es.toList) :
    (mlkem768Incremental.encaps2 es ek).toList = mlkem768Encaps2Fips es.toList ek.toList := by
  rw [mlkem768Incremental_encaps2_toList]
  exact mlkem768Encaps2List_eq_fips_of_esWellFormed hwf ek.toList

/-- Every `es` produced by `mlkem768Incremental.encaps1` satisfies `EsWellFormed` and therefore
    agrees with textbook FIPS 203 `mlkem768Encaps2Fips`. -/
theorem mlkem768Incremental_encaps2_eq_fips_of_encaps1
    {hdr : List (BitVec 8)} {rand : List.Vector (BitVec 8) 32}
    {ct1 : List.Vector (BitVec 8) 960} {es : List.Vector (BitVec 8) 2080}
    {ss : List.Vector (BitVec 8) 32}
    (h1 : mlkem768Incremental.encaps1 hdr rand = some (ct1, es, ss))
    (ek : List.Vector (BitVec 8) 1152) :
    (mlkem768Incremental.encaps2 es ek).toList = mlkem768Encaps2Fips es.toList ek.toList :=
  mlkem768Incremental_encaps2_eq_fips es ek (esWellFormed_of_encaps1 h1)

end LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon
