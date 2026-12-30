/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Pure.Tls
public import VerifiedLibraries.MuslRust.Proofs.Startup.CopyTls
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitTp
public import VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsTail
public import VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsParamTail
import VerifiedLibraries.MuslRust.Proofs.V4.StaticInitTlsV4
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust.Proofs.V4.V5Helpers

/-!
# Parameterized MuslRust `static_init_tls` Proofs (`VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsParam`)

Completes the V4 phdr-scan loop (`Blocks 0..12`) and composes with `StaticInitTlsV4` and
`StaticInitTlsParamTail` to prove all three parameterized `__init_tls` contracts:
1. Small `PT_TLS` fast path (`totSize ≤ 336`, `builtin_tls`):
   `static_init_tls_small_param_ok_of_ctx` / `static_init_tls_small_param_sym_ok`.
2. Large `PT_TLS` `SYS_mmap` slow path (`totSize > 336`), bounded VA/RAM:
   `static_init_tls_mmap_bounded_ok_of_ctx` / `static_init_tls_mmap_bounded_sym_ok`.
3. Large `PT_TLS` `SYS_mmap` slow path (`totSize > 336`), `.oomAllowed`:
   `static_init_tls_mmap_oom_ok_of_ctx` / `static_init_tls_mmap_oom_sym_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.V4
open StaticInitTlsInternal

private theorem bv_page_lo12_add (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0xfff#64) = x := by
  have h := AtomSep.Pure.pageOf_add_lo12Of x
  simpa [Arm64.Obj.pageOf, Arm64.Obj.lo12Of] using h

private theorem readSlice4_eq_leBytes32_word32 {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 4 ≤ bs.length) :
    AtomSep.Pure.readSlice bs off 4 = leBytes32 (word32OfBytesLE bs off) :=
  (AtomSep.Pure.leBytes32_word32OfBytesLE hbnd).symm

private theorem phdr_cur_next_addr (phdrAddr : BitVec 64) (idx : Nat) :
    (phdrAddr + BitVec.ofNat 64 (56 * idx)) + 56#64 = phdrAddr + BitVec.ofNat 64 (56 * (idx + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (56 * idx) + BitVec.ofNat 64 56 = BitVec.ofNat 64 (56 * (idx + 1))
  rw [ofNat64_add, Nat.mul_succ]

private theorem tls_cond_step_ne {tlsIdx idx : Nat} {a b : BitVec 64} (hne : idx ≠ tlsIdx) :
    (if tlsIdx < idx then a else b) = (if tlsIdx < idx + 1 then a else b) := by
  by_cases hlt : tlsIdx < idx
  · have hlt' : tlsIdx < idx + 1 := by omega
    simp only [hlt, hlt', ↓reduceIte]
  · have hlt' : ¬ (tlsIdx < idx + 1) := by omega
    simp only [hlt, hlt', ↓reduceIte]

private theorem step_load_u64_slice {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 64}
    (hPull : P ⊢ ptsTo base dq bs ∗ F)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + 8 ≤ bs.length)
    (hVal : word64OfBytesLE bs off = v)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  refine Entails.trans hPull ?_
  refine ProofLib.Core.V5.wpOps_load_slice_u64_pulled_erased (A := arm64V4Arch) rfl hAddr hBnd ?_
  rwa [hVal]

private theorem step_load_u32_slice {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 32}
    (hPull : P ⊢ ptsTo base dq bs ∗ F)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + 4 ≤ bs.length)
    (hVal : word32OfBytesLE bs off = v)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w32 v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w32 addrVar :: rest) env k := by
  refine Entails.trans hPull ?_
  refine ProofLib.Core.V5.wpOps_load_slice_u32_pulled_erased (A := arm64V4Arch) rfl hAddr hBnd ?_
  rwa [hVal]

private theorem step_store_u32_slice {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 32}
    (hPull : P ⊢ ptsTo base .full bs ∗ F)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = .int .w32 v)
    (hBnd : off + 4 ≤ bs.length)
    (hCont : (ptsTo base .full (AtomSep.Pure.writeSlice bs off (Arm64.leBytes32 v)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w32 addrVar valVar :: rest) env k := by
  refine Entails.trans hPull ?_
  refine ProofLib.Core.V5.wpOps_store_slice_erased (A := arm64V4Arch)
    hAddr (by rw [hVal]; rfl) (AtomSep.Pure.leBytes32_length v) hBnd rfl ?_
  unfold AtomSep.Pure.writeSlice at hCont
  rw [AtomSep.Pure.leBytes32_length] at hCont
  exact hCont

private theorem step_assert_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {condVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hCond : (envGet env condVar).asBool = true)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.assert condVar :: rest) env k := by
  have heq := ProofLib.V4.wpOp_assert_true_eq arm64V4Arch .erased envCtx cfg ab onExit condVar env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) hCond
  change P ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.assert condVar) env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
  exact heq.symm ▸ hCont

private theorem step_condBr_split {envCtx : Arm64EnvCtx} {blkId tBlk eBlk : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cond : VarId} {tArgs eArgs : List VarId} {env : List Val} {P : SepProp}
    (hT : (envGet env cond).asBool = true → P ⊢ jump tBlk (envGetList env tArgs))
    (hF : (envGet env cond).asBool = false → P ⊢ jump eBlk (envGetList env eArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env := by
  rw [show wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env =
      if (envGet env cond).asBool then jump tBlk (envGetList env tArgs) else jump eBlk (envGetList env eArgs) from
    ProofLib.V4.wpTerm_condBr_erased_eq arm64V4Arch envCtx blkId jump post tailPost cond tBlk tArgs eBlk eArgs env]
  cases h : (envGet env cond).asBool with
  | true => simpa using hT h
  | false => simpa using hF h

private theorem step_br_erased {envCtx : Arm64EnvCtx} {blkId tgt : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {args : List VarId} {env : List Val} {P : SepProp}
    (h : P ⊢ jump tgt (envGetList env args)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.br tgt args) env := by
  simpa only [wpTerm, arm64V4Arch_emitLeak_erased, emp_sepConj] using h

/-- Parameterized V5 phdr-scan loop at Block `5` of `init_tls_setup_split_l2`. -/
private theorem phdr_scan_loop_split_v4
    (pl : LinkPlacement) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (auxAddr phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (libcBs : List (BitVec 8))
    (post : List Val → SepProp)
    (hMainTls : envCtx.symAddr 3 = pl.atomAddr main_tlsAtomId)
    (hLibc : envCtx.symAddr 4 = pl.symAddr "__libc")
    (haux_len : 48 ≤ auxBytes.length)
    (haux32 : word64OfBytesLE auxBytes 0x20 = 56#64)
    (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum.toNat)
    (hphdr6 : ∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
      word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr)
    (htls_iff : ∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx))
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align)
    (halign : Pure.IsTlsAlign align)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hPost :
      let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
      let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
      let totSizeBV := Pure.tlsTotalSize tdataVaddr memsz align
      let totSize := totSizeBV.toNat
      let retVals : List Val := if totSize ≤ Pure.builtinTlsBytes then [] else [.int .w64 totSizeBV]
      (ptsTo auxAddr auxDq auxBytes ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗
        (∃ₛ stackSzOut,
          ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
        ptsTo (pl.atomAddr main_tlsAtomId) .full
          (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
        ptsTo (pl.symAddr "__libc") .full
          (staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs)) ⊢
        post retVals) :
    let Rfix : SepProp :=
      ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full libcBs
    ∀ (rem idx : Nat) (stackSzCur : List (BitVec 8)),
      idx + rem = phnum.toNat →
      stackSzCur.length = default_stacksizeAtom.size →
      (ptsTo auxAddr auxDq auxBytes ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗ Rfix) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg init_tls_setup_split_l2 ab post (fun _ => ⌜False⌝) onExit 5
          [.int .w64 auxAddr,
           .int .w64 (phdrAddr + BitVec.ofNat 64 (56 * idx)),
           .int .w64 0#64,
           .int .w64 (BitVec.ofNat 64 rem),
           .int .w64 0#64,
           .int .w64 (if tlsIdx < idx then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64),
           .int .w64 (pl.symAddr "__default_stacksize"),
           .int .w64 phdrAddr,
           .int .w64 0x6474e551#64,
           .int .w64 0x800000#64] := by
  intro Rfix rem
  induction rem with
  | zero =>
      intro idx stackSzCur hsum hstack_len
      have hidx_eq : idx = phnum.toNat := by omega
      have htls_seen : tlsIdx < idx := by omega
      prog_enter
      repeat prog_pure
      dsimp only [wpOps]
      refine step_condBr_split (fun _ => ?_) (fun hZero => ?_)
      · simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          htls_seen, ↓reduceIte]
        have hTail := static_init_tls_setup_param_at_blk13 pl envCtx cfg ab onExit
          phdrAddr phnum tdataVaddr tlsIdx filesz memsz align phdrDq phdrBytes libcBs
          (ptsTo auxAddr auxDq auxBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut))
          post
          hMainTls hLibc hphdr_pos hphdr_len hphdr_bound htls_lt
          htls_vaddr htls_filesz htls_memsz htls_align halign hlibc_len
          (Entails.trans (by sep_perm) hPost)
        refine Entails.trans ?_ hTail
        refine Entails.trans
          (Q := ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗
            (ptsTo phdrAddr phdrDq phdrBytes ∗ Rfix ∗ ptsTo auxAddr auxDq auxBytes))
          (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (pack_stacksize_out pl stackSzCur hstack_len)) ?_
        dsimp only [Rfix]; sep_perm
      · simp [envGet] at hZero
  | succ rem' ih =>
      intro idx stackSzCur hsum hstack_len
      have hidx_lt : idx < phnum.toNat := by omega
      have hrem_ne : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 :=
        ofNat64_succ_ne_zero (by have := phnum.isLt; omega)
      have hLatch : ∀ (stackSzNext : List (BitVec 8)),
          stackSzNext.length = default_stacksizeAtom.size →
          (ptsTo auxAddr auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzNext ∗ Rfix) ⊢
            wpBlockTerm arm64V4Arch .erased envCtx cfg init_tls_setup_split_l2 ab post (fun _ => ⌜False⌝) onExit 4
              [.int .w64 auxAddr,
               .int .w64 (phdrAddr + BitVec.ofNat 64 (56 * idx)),
               .int .w64 0#64,
               .int .w64 (BitVec.ofNat 64 (rem' + 1)),
               .int .w64 0#64,
               .int .w64 (if tlsIdx < idx + 1 then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64),
               .int .w64 (pl.symAddr "__default_stacksize"),
               .int .w64 phdrAddr,
               .int .w64 0x6474e551#64,
               .int .w64 0x800000#64] := by
        intro stackSzNext hstackNext_len
        prog_enter
        repeat prog_pure
        refine step_load_u64_slice (base := auxAddr) (dq := auxDq) (bs := auxBytes)
          (off := 0x20) (v := 56#64) (by sep_perm)
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64])
          (by omega) haux32 ?_
        repeat prog_pure
        dsimp only [wpOps]
        refine step_br_erased ?_
        simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ofNat64_succ_sub_one, phdr_cur_next_addr]
        exact Entails.trans (by sep_perm) (ih (idx + 1) stackSzNext (by omega) hstackNext_len)
      prog_enter
      repeat prog_pure
      dsimp only [wpOps]
      refine step_condBr_split (fun hZero => ?_) (fun _ => ?_)
      · exact False.elim (hrem_ne (beq_iff_eq.mp (by simpa [envGet] using hZero)))
      simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      prog_enter
      let ptype : BitVec 32 := word32OfBytesLE phdrBytes (56 * idx)
      refine step_load_u32_slice (base := phdrAddr) (dq := phdrDq) (bs := phdrBytes)
        (off := 56 * idx) (v := ptype) (by sep_perm) rfl (by omega) rfl ?_
      repeat prog_pure
      dsimp only [wpOps]
      refine step_condBr_split (fun hEq6 => ?_) (fun _ => ?_)
      · have hEq6' : ptype = 6#32 := beq_iff_eq.mp (by simpa [envGet] using hEq6)
        have hne_tls : idx ≠ tlsIdx := by
          intro heq
          have h7 : ptype = 7#32 := (htls_iff idx hidx_lt).mpr heq
          rw [hEq6'] at h7; exact absurd h7 (by decide)
        have hpvaddr : word64OfBytesLE phdrBytes (56 * idx + 0x10) = phdrAddr :=
          hphdr6 idx hidx_lt hEq6'
        simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        prog_enter
        repeat prog_pure
        refine step_load_u64_slice (base := phdrAddr) (dq := phdrDq) (bs := phdrBytes)
          (off := 56 * idx + 0x10) (v := phdrAddr) (by sep_perm)
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
            BitVec.add_assoc, ofNat64_add])
          (by omega) hpvaddr ?_
        repeat prog_pure
        dsimp only [wpOps]
        refine step_br_erased ?_
        simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          BitVec.sub_self, tls_cond_step_ne hne_tls]
        exact Entails.trans (by sep_perm) (hLatch stackSzCur hstack_len)
      · simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        prog_enter
        repeat prog_pure
        dsimp only [wpOps]
        refine step_condBr_split (fun _ => ?_) (fun hNe2 => ?_)
        · simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          prog_enter
          repeat prog_pure
          dsimp only [wpOps]
          refine step_condBr_split (fun hNe7 => ?_) (fun hNe7 => ?_)
          · have hne7' : ptype ≠ 7#32 := by
              simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asBool] at hNe7
              exact bne_iff_ne.mp hNe7
            have hne_tls : idx ≠ tlsIdx := by
              intro heq; exact hne7' ((htls_iff idx hidx_lt).mpr heq)
            simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            prog_enter
            repeat prog_pure
            dsimp only [wpOps]
            refine step_condBr_split (fun _ => ?_) (fun _ => ?_)
            · simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                tls_cond_step_ne hne_tls]
              exact Entails.trans (by sep_perm) (hLatch stackSzCur hstack_len)
            · simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              prog_enter
              repeat prog_pure
              let pmemsz : BitVec 64 := word64OfBytesLE phdrBytes (56 * idx + 0x28)
              let curSz : BitVec 32 := word32OfBytesLE stackSzCur 0
              have hszBnd : 4 ≤ stackSzCur.length := by rw [hstack_len]; decide
              refine step_load_u64_slice (base := phdrAddr) (dq := phdrDq) (bs := phdrBytes)
                (off := 56 * idx + 0x28) (v := pmemsz) (by sep_perm)
                (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
                  BitVec.add_assoc, ofNat64_add])
                (by omega) rfl ?_
              refine step_load_u32_slice (base := pl.symAddr "__default_stacksize") (dq := .full)
                (bs := stackSzCur) (off := 0) (v := curSz) (by sep_perm)
                (by simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.getD_some, Val.as64, BitVec.add_zero])
                (by omega) rfl ?_
              repeat prog_pure
              dsimp only [wpOps]
              refine step_condBr_split (fun _ => ?_) (fun _ => ?_)
              · simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                  tls_cond_step_ne hne_tls]
                exact Entails.trans (by sep_perm) (hLatch stackSzCur hstack_len)
              · simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                prog_enter
                repeat prog_pure
                let newVal : BitVec 32 :=
                  (if pmemsz.ule 0x800000#64 then pmemsz else 0x800000#64).truncate 32
                refine step_store_u32_slice (base := pl.symAddr "__default_stacksize")
                  (bs := stackSzCur) (off := 0) (v := newVal) (by sep_perm)
                  (by simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                    Option.getD_some, Val.as64, BitVec.add_zero])
                  rfl (by omega) ?_
                let stackSzNext := AtomSep.Pure.writeSlice stackSzCur 0 (Arm64.leBytes32 newVal)
                have hNextLen : stackSzNext.length = default_stacksizeAtom.size := by
                  dsimp only [stackSzNext]
                  rw [AtomSep.Pure.writeSlice_length
                    (by rw [AtomSep.Pure.leBytes32_length]; omega)]
                  exact hstack_len
                dsimp only [wpOps]
                refine step_br_erased ?_
                simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                  tls_cond_step_ne hne_tls]
                exact Entails.trans (by sep_perm) (hLatch stackSzNext hNextLen)
          · have heq_tls : idx = tlsIdx := by
              simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asBool] at hNe7
              exact (htls_iff idx hidx_lt).mp (bne_eq_false_iff_eq.mp hNe7)
            simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            prog_enter
            repeat prog_pure
            dsimp only [wpOps]
            refine step_br_erased ?_
            have hLtSelf : tlsIdx < tlsIdx + 1 := Nat.lt_succ_self tlsIdx
            simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, heq_tls]
            rw [← heq_tls]
            have hLatch' := hLatch stackSzCur hstack_len
            simp only [heq_tls, hLtSelf, ↓reduceIte] at hLatch'
            rw [← heq_tls] at hLatch'
            exact Entails.trans (by sep_perm) hLatch'
        · have hne_tls : idx ≠ tlsIdx := by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asBool] at hNe2
            intro heq
            have h7 : ptype = 7#32 := (htls_iff idx hidx_lt).mpr heq
            rw [bne_eq_false_iff_eq.mp hNe2] at h7; exact absurd h7 (by decide)
          simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          prog_enter
          repeat prog_pure
          dsimp only [wpOps]
          refine step_condBr_split (fun _ => ?_) (fun hDynZ => ?_)
          · simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
              tls_cond_step_ne hne_tls]
            exact Entails.trans (by sep_perm) (hLatch stackSzCur hstack_len)
          · simp [envGet] at hDynZ

/-- Full V5 WP proof for `init_tls_setup_split_l2` (Block `0` → `phdr_scan_loop_split_v4` →
    Block `19` or Block `16`). -/
private theorem init_tls_setup_split_wp_v4
    (pl : LinkPlacement) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (auxAddr phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (post : List Val → SepProp)
    (hStackSz : envCtx.symAddr 2 = pl.symAddr "__default_stacksize")
    (hMainTls : envCtx.symAddr 3 = pl.atomAddr main_tlsAtomId)
    (hLibc : envCtx.symAddr 4 = pl.symAddr "__libc")
    (hDyn : envCtx.symAddr 6 = pl.symAddr "_DYNAMIC")
    (hDynZero : pl.symAddr "_DYNAMIC" = 0#64)
    (haux_len : 48 ≤ auxBytes.length)
    (haux24 : word64OfBytesLE auxBytes 0x18 = phdrAddr)
    (haux32 : word64OfBytesLE auxBytes 0x20 = 56#64)
    (haux40 : word64OfBytesLE auxBytes 0x28 = phnum)
    (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum.toNat)
    (hphdr6 : ∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
      word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr)
    (htls_iff : ∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx))
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align)
    (halign : Pure.IsTlsAlign align)
    (hstack_len : stackSzBs.length = default_stacksizeAtom.size)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hPost :
      let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
      let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
      let totSizeBV := Pure.tlsTotalSize tdataVaddr memsz align
      let totSize := totSizeBV.toNat
      let retVals : List Val := if totSize ≤ Pure.builtinTlsBytes then [] else [.int .w64 totSizeBV]
      (ptsTo auxAddr auxDq auxBytes ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗
        (∃ₛ stackSzOut,
          ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
        ptsTo (pl.atomAddr main_tlsAtomId) .full
          (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
        ptsTo (pl.symAddr "__libc") .full
          (staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs)) ⊢
        post retVals) :
    (ptsTo auxAddr auxDq auxBytes ∗
      ptsTo phdrAddr phdrDq phdrBytes ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
      ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full libcBs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg init_tls_setup_split_l2 ab post (fun _ => ⌜False⌝) onExit 0
        [.int .w64 auxAddr] := by
  prog_enter
  repeat prog_pure
  refine step_load_u64_slice (base := auxAddr) (dq := auxDq) (bs := auxBytes)
    (off := 0x18) (v := phdrAddr) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64])
    (by omega) haux24 ?_
  repeat prog_pure
  refine step_assert_erased (by simp [envGet]) ?_
  repeat prog_pure
  refine step_load_u64_slice (base := auxAddr) (dq := auxDq) (bs := auxBytes)
    (off := 0x28) (v := phnum) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64])
    (by omega) haux40 ?_
  dsimp only [wpOps]
  refine step_br_erased ?_
  have hA2 : arm64V4Arch.symAddr envCtx 2 = pl.symAddr "__default_stacksize" := hStackSz
  have hA6 : arm64V4Arch.symAddr envCtx 6 = 0#64 := by
    change envCtx.symAddr 6 = 0#64; rw [hDyn, hDynZero]
  have hPhnumEq : BitVec.ofNat 64 phnum.toNat = phnum := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hTlsNotLt0 : ¬ (tlsIdx < 0) := Nat.not_lt_zero tlsIdx
  have hPhdr0 : phdrAddr + BitVec.ofNat 64 (56 * 0) = phdrAddr := by simp
  have hLoop := phdr_scan_loop_split_v4 pl envCtx cfg ab onExit
    auxAddr phdrAddr phnum tdataVaddr tlsIdx filesz memsz align
    auxDq auxBytes phdrDq phdrBytes libcBs post
    hMainTls hLibc haux_len haux32
    hphdr_pos hphdr_len hphdr_bound htls_lt hphdr6 htls_iff
    htls_vaddr htls_filesz htls_memsz htls_align halign hlibc_len hPost
    phnum.toNat 0 stackSzBs (Nat.zero_add _) hstack_len
  simp only [hPhdr0, hPhnumEq, hTlsNotLt0, ↓reduceIte] at hLoop
  simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hA2, hA6]
  exact Entails.trans (by sep_perm) hLoop

private theorem stackBelow_96_check (sp : BitVec 64) :
    StackBelow sp 96 ⊢ ⌜16 ≤ sp.toNat⌝ ∗ StackBelow sp 96 := by
  refine Entails.trans (stackBelow_alloc (sp := sp) (cap := 96) (frame := 16) (by decide)) ?_
  refine pure_sepConj_elim_left fun h16 => pure_sepConj_intro_left h16 ?_
  exact Entails.of_eq (by simpa using stackBelow_free_uninit (sp := sp) (rem := 80) h16)

public section

/-! ## Parameterized Small `PT_TLS` (`totSize ≤ 336`, `builtin_tls` Fast Path) -/

/-- Parameterized small-`PT_TLS` `static_init_tls` proof over persistent `ctx` and callee specs. -/
theorem static_init_tls_small_param_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hcopy : ∀ (libcBs' : List (BitVec 8)),
      let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
      let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
      let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false)) ctx
        (copyTlsParamSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
          filesz modSize align modOff totSize Pure.builtinTlsBytes
          .full tdataDq .full tdataBytes libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false)) ctx
        (initTpSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs)) :
    AbiCallOk onExit (pl.atomAddr init_tlsAtom.id) ctx
      (staticInitTlsSmallParamSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        filesz memsz align
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  refine AbiCallOk.of_exact_stack fun rb0 hsp0 => ?_
  dsimp only [staticInitTlsSmallParamSpec]
  refine Reaches.mono_pre
    (P' := ⌜48 ≤ auxBytes.length ∧
        rb0.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
        word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
        word64OfBytesLE auxBytes 0x20 = 56#64 ∧
        word64OfBytesLE auxBytes 0x28 = phnum ∧
        0 < phdrAddr.toNat ∧
        phdrBytes.length = 56 * phnum.toNat ∧
        phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
        tlsIdx < phnum.toNat ∧
        (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
          word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
        (∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
        Pure.IsTlsAlign align ∧
        filesz ≤ memsz ∧
        memsz + 3 * align + 0x100 < 2 ^ 64 ∧
        (Pure.tlsTotalSize tdataVaddr memsz align).toNat ≤ Pure.builtinTlsBytes ∧
        tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
        tdataBytes.length = filesz ∧
        pl.symAddr "_DYNAMIC" = 0#64 ∧
        pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
        (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
        stackSzBs.length = default_stacksizeAtom.size ∧
        libcBs.length = libcAtom.size ∧
        sysinfoBs.length = sysinfoAtom.size⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 96 ∗
        ptsTo rb0.x0 auxDq auxBytes ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo tdataVaddr tdataDq tdataBytes ∗
        BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        tpidrOwn .full oldTp))
    (by sep_perm)
    (Reaches.pure_left fun ⟨haux_len, _haux_nw, haux24, haux32, haux40,
        hphdr_pos, hphdr_len, hphdr_bound, htls_lt, hphdr6, htls_iff,
        htls_vaddr, htls_filesz, htls_memsz, htls_align,
        halign, hfilesz_le, hnoWrap, htot_le, htdata_bound, htdata_len,
        hdyn_zero, hmain_ne, hbuiltin_bound, hstack_len, hlibc_len, hsys_len⟩ => ?_)
  let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
  let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
  let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
  have ⟨hmodSize_ge, _⟩ := Pure.tlsModuleSize_bounds (tdataVaddr := tdataVaddr) (memsz := memsz) halign (by omega)
  have ⟨htot_ge, _⟩ := Pure.tlsTotalSize_bounds (tdataVaddr := tdataVaddr) (memsz := memsz) halign hnoWrap
  have hMainBss : BssDataAtomInit main_tlsAtom pl ⊢
      ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) :=
    Entails.of_eq rfl
  have hBuiltinBss : BssDataAtomInit builtin_tlsAtom pl ⊢
      ptsTo (pl.atomAddr builtin_tlsAtomId) .full (List.replicate Pure.builtinTlsBytes 0#8) :=
    Entails.of_eq rfl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s == 2 then pl.symAddr "__default_stacksize"
        else if s == 3 then pl.atomAddr main_tlsAtomId
        else if s == 4 then pl.symAddr "__libc"
        else if s == 5 then pl.atomAddr builtin_tlsAtomId
        else if s == 6 then pl.symAddr "_DYNAMIC"
        else if s == 7 then Arm64.Obj.pageOf (pl.gotSlot (.sym "_DYNAMIC" true))
        else 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  let setupPre : SepProp :=
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
    ptsTo (pl.symAddr "__libc") .full libcBs
  let setupPost : SepProp :=
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
    ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs)
  let Rframe : SepProp :=
    ctx ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    ptsTo (pl.atomAddr builtin_tlsAtomId) .full (List.replicate Pure.builtinTlsBytes 0#8) ∗
    tpidrOwn .full oldTp
  have hSetup :=
    Reaches.frame (R := Rframe)
      (init_tls_setup_split_reaches_v4 (onExit := onExit) pl ctx envCtx rb0 96
        setupPre setupPost (fun _ => ⌜False⌝)
        hcode hgot rfl rfl rfl rfl rfl hsp0 (by decide)
        (fun tp ab => by
          dsimp only [setupPre, setupPost, wpFnTerm]
          exact init_tls_setup_split_wp_v4 pl envCtx { tlsBase := tp } ab (fun out _ => onExit out)
            rb0.x0 phdrAddr phnum tdataVaddr tlsIdx filesz memsz align
            auxDq auxBytes phdrDq phdrBytes stackSzBs libcBs
            (fun rets => match rets with | [] => |==> setupPost | [.int .w64 _] => |==> ⌜False⌝ | _ => ⌜False⌝)
            rfl rfl rfl rfl hdyn_zero haux_len haux24 haux32 haux40
            hphdr_pos hphdr_len hphdr_bound htls_lt hphdr6 htls_iff
            htls_vaddr htls_filesz htls_memsz htls_align halign hstack_len hlibc_len
            (by
              simp only [show (Pure.tlsTotalSize tdataVaddr memsz align).toNat ≤ Pure.builtinTlsBytes from htot_le,
                ↓reduceIte]
              exact bupd_intro _)))
  refine Reaches.mono_pre
    (P' := ⌜16 ≤ rb0.sp.toNat⌝ ∗ ((ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 96 ∗ setupPre) ∗ Rframe))
    (by
      have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
      refine Entails.trans
        (Q := (ctx ∗ ctx) ∗ StackBelow rb0.sp 96 ∗
          BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
          (regsOwn rb0 ∗ ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
            ptsTo (pl.symAddr "__libc") .full libcBs ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            tpidrOwn .full oldTp))
        (Entails.trans (by sep_perm) (sepConj_mono_left _ hDup)) ?_
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono (stackBelow_96_check rb0.sp)
          (sepConj_mono hMainBss (sepConj_mono_left _ hBuiltinBss)))) ?_
      dsimp only [setupPre, Rframe]
      sep_perm)
    (Reaches.pure_left fun hSp16 => ?_)
  refine Reaches.bind hSetup fun pc1 => ?_
  have hDropRight :
      ((∃ₛ rb1 : MachineRegs,
          ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ((⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗ setupPost) ∨ₛ
           (⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗ ⌜False⌝))) ∗ Rframe) ⊢
      (∃ₛ rb1 : MachineRegs,
        ⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗
        ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          setupPost ∗
          ptsTo tdataVaddr tdataDq tdataBytes ∗
          ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
          ptsTo (pl.atomAddr builtin_tlsAtomId) .full (List.replicate Pure.builtinTlsBytes 0#8) ∗
          tpidrOwn .full oldTp)) := by
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rb1 => Entails.trans ?_ (sepExists_intro _ rb1)
    have hOr : ((⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗ setupPost) ∨ₛ
        (⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗ ⌜False⌝)) ⊢
        (⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗ setupPost) :=
      sepOr_elim (Entails.refl _) (Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))
    refine Entails.trans (sepConj_mono_left Rframe
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hOr))))) ?_
    dsimp only [Rframe]; sep_perm
  refine Reaches.mono_pre hDropRight (Reaches.exists_left fun rb1 =>
    Reaches.pure_left fun hPc1 => Reaches.pure_left fun hCs1 => ?_)
  subst hPc1
  let libcSetup := staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs
  let copySpec := copyTlsParamSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
    filesz modSize align modOff totSize Pure.builtinTlsBytes
    .full tdataDq .full tdataBytes libcSetup
  let mem := pl.atomAddr builtin_tlsAtom.id
  let initTpSpec' := initTpSpec pl oldTp (copyTlsTdBsParam totSize mem)
    libcSetup sysinfoDq sysinfoBs
  let td := Pure.copyTlsTd align mem
  let tp := Pure.copyTlsTp align mem
  let Rcopy : SepProp :=
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  let Rinit : MachineRegs → SepProp := fun rb2 =>
    ⌜rb2.x0 = td ∧ tp = td + 0xc8#64 ∧ tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧
      tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut)
  let Rpost : SepProp :=
    ⌜tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧ tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗
    ErrnoOwn ∗
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcOutParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs
  have hLibcSlices := staticInitTlsLibcSetupParam_slices (pl.atomAddr main_tlsAtom.id) totSize align hlibc_len
  have hLibcSetupLen := staticInitTlsLibcSetupParam_length (pl.atomAddr main_tlsAtom.id) totSize align hlibc_len
  have hTail := init_tls_tail_reaches_v4 (onExit := onExit) pl ctx rb0 rb1 96
    copySpec initTpSpec' Rcopy Rinit Rpost
    hcode hsp0 hSp16 (by decide) (by dsimp [copySpec, copyTlsParamSpec]; decide)
    (by dsimp [initTpSpec', initTpSpec]; decide) hCs1
    (hcopy libcSetup)
    (hinit_tp (copyTlsTdBsParam totSize mem) libcSetup)
    (fun rb2 => by
      dsimp only [copySpec, copyTlsParamSpec, initTpSpec', initTpSpec, Rcopy, Rinit]
      refine Entails.trans
        (Q := ⌜rb2.x0 = td ∧ td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
            tp = td + 0xc8#64 ∧ tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧
            tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
          (ptsTo td .full (copyTlsTdBsParam totSize mem) ∗
           ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
           ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
           ptsTo tdataVaddr tdataDq tdataBytes ∗
           ptsTo (pl.symAddr "__libc") .full libcSetup ∗
           ptsTo rb0.x0 auxDq auxBytes ∗
           ptsTo phdrAddr phdrDq phdrBytes ∗
           (∃ₛ stackSzOut,
             ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
             ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
           ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
           tpidrOwn .full oldTp))
        (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hrb2, htd_bnd, htp_eq, htp_al, htp_8, htp_nw⟩ => ?_
      refine Entails.trans
        (Q := ((ptsTo td .full (copyTlsTdBsParam totSize mem) ∗
            ptsTo (pl.symAddr "__libc") .full libcSetup ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            tpidrOwn .full oldTp) ∗
          (ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut))) ∗
          ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff))
        (by sep_perm) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      refine sepConj_mono ?_ ?_
      · refine pure_sepConj_intro_left
          ⟨by rw [hrb2]; exact htd_bnd, copyTlsTdBsParam_length totSize mem, hLibcSetupLen, hsys_len⟩ ?_
        rw [hrb2]; exact Entails.refl _
      · exact pure_sepConj_intro_left ⟨hrb2, htp_eq, htp_al, htp_8, htp_nw⟩ (Entails.refl _))
    (fun rb2 rb3 => by
      dsimp only [initTpSpec', initTpSpec, Rinit, Rpost]
      refine Entails.trans
        (Q := ⌜rb3.x0 = 0#64⌝ ∗
          ⌜rb2.x0 = td ∧ tp = td + 0xc8#64 ∧ tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧
            tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
          (tpidrOwn .discarded (rb2.x0 + 0xc8#64) ∗
            ErrnoOwn ∗
            ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcSetup 0 [1#8]) ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut)))
        (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hx0 =>
        pure_sepConj_elim_left fun ⟨hrb2, htp_eq, htp_al, htp_8, htp_nw⟩ => ?_
      rw [hrb2, ← htp_eq]
      refine pure_sepConj_intro_left hx0 (pure_sepConj_intro_left ⟨htp_al, htp_8, htp_nw⟩ ?_)
      rw [staticInitTlsLibcOutParam_def]
      sep_perm)
  refine Reaches.mono_pre ?_ hTail
  dsimp only [setupPost, copySpec, copyTlsParamSpec, Rcopy]
  refine Entails.trans
    (Q := (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        (ptsTo (pl.atomAddr builtin_tlsAtomId) .full (List.replicate Pure.builtinTlsBytes 0#8) ∗
          ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
          ptsTo tdataVaddr tdataDq tdataBytes ∗
          ptsTo (pl.symAddr "__libc") .full libcSetup) ∗
        (ptsTo rb0.x0 auxDq auxBytes ∗
          ptsTo phdrAddr phdrDq phdrBytes ∗
          (∃ₛ stackSzOut,
            ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
          ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
          tpidrOwn .full oldTp)))
    (by sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ ?_))))
  exact pure_sepConj_intro_left
    ⟨hbuiltin_bound, halign, Nat.le_trans hfilesz_le hmodSize_ge, htot_ge, htot_le,
      (Pure.tlsTotalSize tdataVaddr memsz align).isLt, hmain_ne, htdata_bound, htdata_len,
      hLibcSetupLen, hLibcSlices.1, hLibcSlices.2.1, hLibcSlices.2.2⟩
    (Entails.refl _)

/-- Symbol-level parameterized small-`PT_TLS` `__init_tls` contract (`totSize ≤ 336`). -/
theorem static_init_tls_small_param_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id)
    (hsym_copy : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hsym_init_tp : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set_tp : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_copy : pl.veneerAt init_tlsAtom.id 0x190 = none)
    (hven_memcpy : pl.veneerAt copy_tlsAtom.id 0x74 = none)
    (hven_init_tp : pl.veneerAt init_tlsAtom.id 0x194 = none)
    (hven_set_tp : pl.veneerAt init_tpAtom.id 0x18 = none)
    (hcode_init : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcode_copy : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hcode_tp : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hcode_set : ctx ⊢ CodeAtomLoaded set_thread_areaAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpySpec tdataDq (List.replicate filesz 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_tls") ctx
      (staticInitTlsSmallParamSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        filesz memsz align
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  apply static_init_tls_small_param_ok_of_ctx onExit pl ctx
    oldTp phdrAddr phnum tdataVaddr tlsIdx filesz memsz align
    auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs
    hcode_init hgot
  · intro libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_copy]
    exact copy_tls_param_sym_ok (pl.atomAddr main_tlsAtom.id) tdataVaddr
      filesz (Pure.tlsModuleSize tdataVaddr memsz align).toNat align
      (Pure.tlsModuleOffset tdataVaddr align).toNat
      (Pure.tlsTotalSize tdataVaddr memsz align).toNat Pure.builtinTlsBytes
      .full tdataDq .full tdataBytes libcBs'
      hsym_copy hven_memcpy hcode_copy hmemcpy
  · intro tdBs libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_init_tp]
    exact AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode_tp hcode_set))
      (init_tp_sym_ok oldTp tdBs libcBs' sysinfoDq sysinfoBs hsym_init_tp hsym_set_tp hven_set_tp)

/-! ## Large `PT_TLS` (`totSize > 336`, Inline `SYS_mmap` Slow Path) — Bounded & `.oomAllowed` -/

/-- Large-`PT_TLS` `static_init_tls` proof in bounded VA/RAM mode (`vg : VaGranularity`):
    takes the `+0x140 .. +0x15c` inline `SYS_mmap` path, consuming `physMem (pageAlignUp totSize)`
    and `vaSlotsAt vg 2` and producing existential `mem` with `tpidrOwn .discarded tp`, `ErrnoOwn`,
    initialized TLS block, and `anonRange mem (pageAlignUp totSize)`. -/
theorem static_init_tls_mmap_bounded_ok_of_ctx (vg : VaGranularity)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hcopy : ∀ (libcBs' : List (BitVec 8)),
      let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
      let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
      let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
      let pgLen := Arm64.pageAlignUp totSize
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false)) ctx
        (copyTlsParamSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
          filesz modSize align modOff totSize pgLen
          .full tdataDq .full tdataBytes libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false)) ctx
        (initTpSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs)) :
    AbiCallOk onExit (pl.atomAddr init_tlsAtom.id) ctx
      (staticInitTlsMmapBoundedSpec vg pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        filesz memsz align
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  refine AbiCallOk.of_exact_stack fun rb0 hsp0 => ?_
  dsimp only [staticInitTlsMmapBoundedSpec]
  refine Reaches.mono_pre
    (P' := ⌜48 ≤ auxBytes.length ∧
        rb0.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
        word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
        word64OfBytesLE auxBytes 0x20 = 56#64 ∧
        word64OfBytesLE auxBytes 0x28 = phnum ∧
        0 < phdrAddr.toNat ∧
        phdrBytes.length = 56 * phnum.toNat ∧
        phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
        tlsIdx < phnum.toNat ∧
        (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
          word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
        (∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = BitVec.ofNat 64 filesz ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = BitVec.ofNat 64 memsz ∧
        word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = BitVec.ofNat 64 align ∧
        Pure.IsTlsAlign align ∧
        filesz ≤ memsz ∧
        memsz + 3 * align + 0x100 < 2 ^ 64 ∧
        Pure.builtinTlsBytes < (Pure.tlsTotalSize tdataVaddr memsz align).toNat ∧
        Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat ≤ vg.slotBytes ∧
        tdataVaddr.toNat + filesz ≤ 2 ^ 64 ∧
        tdataBytes.length = filesz ∧
        pl.symAddr "_DYNAMIC" = 0#64 ∧
        pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
        stackSzBs.length = default_stacksizeAtom.size ∧
        libcBs.length = libcAtom.size ∧
        sysinfoBs.length = sysinfoAtom.size⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 96 ∗
        ptsTo rb0.x0 auxDq auxBytes ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo tdataVaddr tdataDq tdataBytes ∗
        BssDataAtomInit main_tlsAtom pl ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        tpidrOwn .full oldTp ∗
        physMem (Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat) ∗
        vaSlotsAt vg 2))
    (by sep_perm)
    (Reaches.pure_left fun ⟨haux_len, _haux_nw, haux24, haux32, haux40,
        hphdr_pos, hphdr_len, hphdr_bound, htls_lt, hphdr6, htls_iff,
        htls_vaddr, htls_filesz, htls_memsz, htls_align,
        halign, hfilesz_le, hnoWrap, htot_gt, hpg_slot, htdata_bound, htdata_len,
        hdyn_zero, hmain_ne, hstack_len, hlibc_len, hsys_len⟩ => ?_)
  let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
  let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
  let totSizeBV := Pure.tlsTotalSize tdataVaddr memsz align
  let totSize := totSizeBV.toNat
  let pgLen := Arm64.pageAlignUp totSize
  have ⟨hmodSize_ge, _⟩ := Pure.tlsModuleSize_bounds (tdataVaddr := tdataVaddr) (memsz := memsz) halign (by omega)
  have ⟨htot_ge, _⟩ := Pure.tlsTotalSize_bounds (tdataVaddr := tdataVaddr) (memsz := memsz) halign hnoWrap
  have htot_le_pg : totSize ≤ pgLen := by
    dsimp only [pgLen]
    unfold Arm64.pageAlignUp
    have hp : Arm64.PAGE_SIZE = 4096 := rfl
    rw [hp]
    omega
  have hMainBss : BssDataAtomInit main_tlsAtom pl ⊢
      ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) :=
    Entails.of_eq rfl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s == 2 then pl.symAddr "__default_stacksize"
        else if s == 3 then pl.atomAddr main_tlsAtomId
        else if s == 4 then pl.symAddr "__libc"
        else if s == 5 then pl.atomAddr builtin_tlsAtomId
        else if s == 6 then pl.symAddr "_DYNAMIC"
        else if s == 7 then Arm64.Obj.pageOf (pl.gotSlot (.sym "_DYNAMIC" true))
        else 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  let setupPre : SepProp :=
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
    ptsTo (pl.symAddr "__libc") .full libcBs
  let setupPost : SepProp :=
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
    ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs)
  let Rframe : SepProp :=
    ctx ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp ∗
    physMem pgLen ∗
    vaSlotsAt vg 2
  have hSetup : Reaches onExit (pl.atomAddr init_tlsAtom.id)
      ((ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 96 ∗ setupPre) ∗ Rframe)
      (fun pc' =>
        (⌜pc' = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗
          ∃ₛ rb1 : MachineRegs,
            ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
            regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
            ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            (⌜rb1.x1 = totSizeBV⌝ ∗ setupPost)) ∗ Rframe) :=
    Reaches.frame (R := Rframe)
      (init_tls_setup_mmap_reaches_v4 (onExit := onExit) pl ctx envCtx rb0 96
        setupPre (fun x1Val => ⌜x1Val = totSizeBV⌝ ∗ setupPost)
        hcode hgot rfl rfl rfl rfl rfl hsp0 (by decide)
        (fun tp ab => by
          dsimp only [setupPre, setupPost, wpFnTerm]
          exact init_tls_setup_split_wp_v4 pl envCtx { tlsBase := tp } ab (fun out _ => onExit out)
            rb0.x0 phdrAddr phnum tdataVaddr tlsIdx filesz memsz align
            auxDq auxBytes phdrDq phdrBytes stackSzBs libcBs
            (fun rets => match rets with
              | [.int .w64 x1Val] => |==> (⌜x1Val = totSizeBV⌝ ∗ setupPost)
              | _ => ⌜False⌝)
            rfl rfl rfl rfl hdyn_zero haux_len haux24 haux32 haux40
            hphdr_pos hphdr_len hphdr_bound htls_lt hphdr6 htls_iff
            htls_vaddr htls_filesz htls_memsz htls_align halign hstack_len hlibc_len
            (by
              have hNotLe : ¬ ((Pure.tlsTotalSize tdataVaddr memsz align).toNat ≤ Pure.builtinTlsBytes) := by
                omega
              simp only [hNotLe, ↓reduceIte]
              exact Entails.trans (pure_sepConj_intro_left rfl (Entails.refl _)) (bupd_intro _))))
  refine Reaches.mono_pre
    (P' := ⌜16 ≤ rb0.sp.toNat⌝ ∗ ((ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 96 ∗ setupPre) ∗ Rframe))
    (by
      have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
      refine Entails.trans
        (Q := (ctx ∗ ctx) ∗ StackBelow rb0.sp 96 ∗
          BssDataAtomInit main_tlsAtom pl ∗
          (regsOwn rb0 ∗ ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
            ptsTo (pl.symAddr "__libc") .full libcBs ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            tpidrOwn .full oldTp ∗ physMem pgLen ∗ vaSlotsAt vg 2))
        (Entails.trans (by sep_perm) (sepConj_mono_left _ hDup)) ?_
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono (stackBelow_96_check rb0.sp) (sepConj_mono_left _ hMainBss))) ?_
      dsimp only [setupPre, Rframe]
      sep_perm)
    (Reaches.pure_left fun hSp16 => ?_)
  refine Reaches.bind hSetup fun pc1 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗
      ∃ₛ rb1 : MachineRegs,
        ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
        ⌜rb1.x1 = totSizeBV⌝ ∗
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          (physMem pgLen ∗ vaSlotsAt vg 2) ∗
          (setupPost ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            tpidrOwn .full oldTp)))
    (by
      refine Entails.trans
        (Q := ⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x140#64⌝ ∗
          ((∃ₛ rb1 : MachineRegs,
            ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
            regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
            ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            (⌜rb1.x1 = totSizeBV⌝ ∗ setupPost)) ∗ Rframe))
        (by sep_perm) ?_
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb1 => Entails.trans ?_ (sepExists_intro _ rb1)
      dsimp only [Rframe]; sep_perm)
    (Reaches.pure_left fun hPc1 => ?_)
  subst hPc1
  refine Reaches.exists_left fun rb1 => Reaches.pure_left fun hCs1 => Reaches.pure_left fun hRb1X1 => ?_
  let libcSetup := staticInitTlsLibcSetupParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs
  let mmapPre : SepProp := physMem pgLen ∗ vaSlotsAt vg 2
  let Rshared : SepProp :=
    setupPost ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  let mmapPost : BitVec 64 → SepProp := fun mem =>
    ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧ mem.toNat % PAGE_SIZE = 0 ∧ mem.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
    ptsTo mem .full (List.replicate pgLen 0#8) ∗
    anonRange mem pgLen
  let copySpec : BitVec 64 → AbiSpec := fun _ =>
    copyTlsParamSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
      filesz modSize align modOff totSize pgLen
      .full tdataDq .full tdataBytes libcSetup
  let initTpSpec' : BitVec 64 → AbiSpec := fun mem =>
    initTpSpec pl oldTp (copyTlsTdBsParam totSize mem) libcSetup sysinfoDq sysinfoBs
  let Rcopy : BitVec 64 → SepProp := fun mem =>
    ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧ mem.toNat % PAGE_SIZE = 0 ∧ mem.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
    anonRange mem pgLen ∗
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  let Rinit : BitVec 64 → MachineRegs → SepProp := fun mem rb2 =>
    let td := Pure.copyTlsTd align mem
    let tp := Pure.copyTlsTp align mem
    ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧ mem.toNat % PAGE_SIZE = 0 ∧ mem.toNat + pgLen ≤ USER_VA_LIMIT ∧
      rb2.x0 = td ∧ tp = td + 0xc8#64 ∧ tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧
      tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
    ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
    anonRange mem pgLen ∗
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut)
  let Rpost : SepProp :=
    ∃ₛ mem : BitVec 64,
      let tp := Pure.copyTlsTp align mem
      ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧
        mem.toNat % PAGE_SIZE = 0 ∧
        mem.toNat + pgLen ≤ USER_VA_LIMIT ∧
        tp.toNat % align = 0 ∧
        tp.toNat % 8 = 0 ∧
        tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
      tpidrOwn .discarded tp ∗
      ErrnoOwn ∗
      ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
      anonRange mem pgLen ∗
      ptsTo rb0.x0 auxDq auxBytes ∗
      ptsTo phdrAddr phdrDq phdrBytes ∗
      ptsTo tdataVaddr tdataDq tdataBytes ∗
      (∃ₛ stackSzOut,
        ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
      ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcOutParam (pl.atomAddr main_tlsAtom.id) totSize align libcBs) ∗
      ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs
  have hLibcSlices := staticInitTlsLibcSetupParam_slices (pl.atomAddr main_tlsAtom.id) totSize align hlibc_len
  have hLibcSetupLen := staticInitTlsLibcSetupParam_length (pl.atomAddr main_tlsAtom.id) totSize align hlibc_len
  exact init_tls_mmap_tail_reaches_v4 (onExit := onExit) pl ctx rb0 rb1 96
    mmapPre Rshared mmapPost copySpec initTpSpec' Rcopy Rinit Rpost
    hcode hsp0 hSp16 (by decide)
    (fun _ => by dsimp [copySpec, copyTlsParamSpec]; decide)
    (fun _ => by dsimp [initTpSpec', initTpSpec]; decide)
    hCs1
    (fun hSvcAl => by
      dsimp only [mmapPre, mmapPost]
      let rbSvc : MachineRegs :=
        { rb1 with x8 := SYS_MMAP, x0 := 0#64, x2 := MMAP_PROT_RW,
                   x3 := MMAP_FLAGS_PRIVATE_ANON, x4 := 0xffffffffffffffff#64, x5 := 0#64 }
      have hx1 : rbSvc.x1.toNat = totSize := by
        dsimp only [rbSvc]; rw [hRb1X1]
      have hStep := Reaches.step_sys_mmap_anon_rw_zero_at vg (onExit := onExit)
        (pc := pl.atomAddr init_tlsAtom.id + 0x158#64) (rb := rbSvc)
        hSvcAl rfl (by rw [hx1]; dsimp only [totSize, totSizeBV]; have : Pure.builtinTlsBytes = 336 := rfl; omega)
        (by rw [hx1]; exact hpg_slot) rfl (Or.inl rfl) rfl
      rw [hx1] at hStep
      refine Reaches.conseq (by sep_perm) (fun pc' => ?_) hStep
      refine sepConj_mono_right _ (sepExists_mono fun mem => ?_)
      sep_cancel)
    (fun _ => hcopy libcSetup)
    (fun mem => hinit_tp (copyTlsTdBsParam totSize mem) libcSetup)
    (fun mem => by
      dsimp only [mmapPost, Rshared, setupPost, copySpec, copyTlsParamSpec, Rcopy]
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
        (pure_sepConj_elim_left fun ⟨hmin, hmod, hlim⟩ => ?_)
      have hmem_nw : mem.toNat + pgLen ≤ 2 ^ 64 := by
        have hU : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
        omega
      refine Entails.trans
        (Q := (ptsTo mem .full (List.replicate pgLen 0#8) ∗
            ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            ptsTo (pl.symAddr "__libc") .full libcSetup) ∗
          (anonRange mem pgLen ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            tpidrOwn .full oldTp))
        (by sep_perm) ?_
      refine sepConj_mono ?_ ?_
      · exact pure_sepConj_intro_left
          ⟨hmem_nw, halign, Nat.le_trans hfilesz_le hmodSize_ge, htot_ge, htot_le_pg,
            totSizeBV.isLt, hmain_ne, htdata_bound, htdata_len, hLibcSetupLen,
            hLibcSlices.1, hLibcSlices.2.1, hLibcSlices.2.2⟩
          (Entails.refl _)
      · exact pure_sepConj_intro_left ⟨hmin, hmod, hlim⟩ (Entails.refl _))
    (fun mem rb2 => by
      dsimp only [copySpec, copyTlsParamSpec, initTpSpec', initTpSpec, Rcopy, Rinit]
      let td := Pure.copyTlsTd align mem
      let tp := Pure.copyTlsTp align mem
      refine Entails.trans
        (Q := ⌜rb2.x0 = td ∧ td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
            tp = td + 0xc8#64 ∧ tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧
            tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
          ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧ mem.toNat % PAGE_SIZE = 0 ∧ mem.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
          (ptsTo td .full (copyTlsTdBsParam totSize mem) ∗
           ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
           ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff) ∗
           ptsTo tdataVaddr tdataDq tdataBytes ∗
           ptsTo (pl.symAddr "__libc") .full libcSetup ∗
           anonRange mem pgLen ∗
           ptsTo rb0.x0 auxDq auxBytes ∗
           ptsTo phdrAddr phdrDq phdrBytes ∗
           (∃ₛ stackSzOut,
             ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
             ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
           ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
           tpidrOwn .full oldTp))
        (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hrb2, htd_bnd, htp_eq, htp_al, htp_8, htp_nw⟩ =>
        pure_sepConj_elim_left fun ⟨hmin, hmod, hlim⟩ => ?_
      refine Entails.trans
        (Q := ((ptsTo td .full (copyTlsTdBsParam totSize mem) ∗
            ptsTo (pl.symAddr "__libc") .full libcSetup ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            tpidrOwn .full oldTp) ∗
          (ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
            anonRange mem pgLen ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut))) ∗
          ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytesParam tdataVaddr filesz modSize align modOff))
        (by sep_perm) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      refine sepConj_mono ?_ ?_
      · refine pure_sepConj_intro_left
          ⟨by rw [hrb2]; exact htd_bnd, copyTlsTdBsParam_length totSize mem, hLibcSetupLen, hsys_len⟩ ?_
        rw [hrb2]; exact Entails.refl _
      · exact pure_sepConj_intro_left
          ⟨hmin, hmod, hlim, hrb2, htp_eq, htp_al, htp_8, htp_nw⟩ (Entails.refl _))
    (fun mem rb2 rb3 => by
      dsimp only [initTpSpec', initTpSpec, Rinit, Rpost]
      let td := Pure.copyTlsTd align mem
      let tp := Pure.copyTlsTp align mem
      refine Entails.trans
        (Q := ⌜rb3.x0 = 0#64⌝ ∗
          ⌜MMAP_MIN_ADDR ≤ mem.toNat ∧ mem.toNat % PAGE_SIZE = 0 ∧ mem.toNat + pgLen ≤ USER_VA_LIMIT ∧
            rb2.x0 = td ∧ tp = td + 0xc8#64 ∧ tp.toNat % align = 0 ∧ tp.toNat % 8 = 0 ∧
            tp.toNat + modOff + modSize ≤ 2 ^ 64⌝ ∗
          (tpidrOwn .discarded (rb2.x0 + 0xc8#64) ∗
            ErrnoOwn ∗
            ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcSetup 0 [1#8]) ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            ptsTo (tp + BitVec.ofNat 64 modOff) .full (tdataBytes ++ List.replicate (modSize - filesz) 0#8) ∗
            anonRange mem pgLen ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut)))
        (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hx0 =>
        pure_sepConj_elim_left fun ⟨hmin, hmod, hlim, hrb2, htp_eq, htp_al, htp_8, htp_nw⟩ => ?_
      rw [hrb2, ← htp_eq]
      refine pure_sepConj_intro_left hx0 ?_
      refine Entails.trans ?_ (sepExists_intro _ mem)
      refine pure_sepConj_intro_left ⟨hmin, hmod, hlim, htp_al, htp_8, htp_nw⟩ ?_
      rw [staticInitTlsLibcOutParam_def]
      sep_perm)

/-- Symbol-level bounded large-`PT_TLS` `__init_tls` contract (`totSize > 336`). -/
theorem static_init_tls_mmap_bounded_sym_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id)
    (hsym_copy : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hsym_init_tp : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set_tp : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_copy : pl.veneerAt init_tlsAtom.id 0x190 = none)
    (hven_memcpy : pl.veneerAt copy_tlsAtom.id 0x74 = none)
    (hven_init_tp : pl.veneerAt init_tlsAtom.id 0x194 = none)
    (hven_set_tp : pl.veneerAt init_tpAtom.id 0x18 = none)
    (hcode_init : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcode_copy : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hcode_tp : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hcode_set : ctx ⊢ CodeAtomLoaded set_thread_areaAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpySpec tdataDq (List.replicate filesz 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_tls") ctx
      (staticInitTlsMmapBoundedSpec vg pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        filesz memsz align
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  apply static_init_tls_mmap_bounded_ok_of_ctx vg onExit pl ctx
    oldTp phdrAddr phnum tdataVaddr tlsIdx filesz memsz align
    auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs
    hcode_init hgot
  · intro libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_copy]
    exact copy_tls_param_sym_ok (pl.atomAddr main_tlsAtom.id) tdataVaddr
      filesz (Pure.tlsModuleSize tdataVaddr memsz align).toNat align
      (Pure.tlsModuleOffset tdataVaddr align).toNat
      (Pure.tlsTotalSize tdataVaddr memsz align).toNat
      (Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat)
      .full tdataDq .full tdataBytes libcBs'
      hsym_copy hven_memcpy hcode_copy hmemcpy
  · intro tdBs libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_init_tp]
    exact AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode_tp hcode_set))
      (init_tp_sym_ok oldTp tdBs libcBs' sysinfoDq sysinfoBs hsym_init_tp hsym_set_tp hven_set_tp)

/-- Large-`PT_TLS` `static_init_tls` proof in `.oomAllowed` mode: mints `physMem (pageAlignUp totSize)`
    and `vaSlots 2` from `oomAllowed ∗ vaSlots 1`, delegates to `static_init_tls_mmap_bounded_ok_of_ctx .gib64`,
    and returns `oomAllowed ∗ vaSlots 1` untouched. -/
theorem static_init_tls_mmap_oom_ok_of_ctx
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hcopy : ∀ (libcBs' : List (BitVec 8)),
      let modSize := (Pure.tlsModuleSize tdataVaddr memsz align).toNat
      let modOff := (Pure.tlsModuleOffset tdataVaddr align).toNat
      let totSize := (Pure.tlsTotalSize tdataVaddr memsz align).toNat
      let pgLen := Arm64.pageAlignUp totSize
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false)) ctx
        (copyTlsParamSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
          filesz modSize align modOff totSize pgLen
          .full tdataDq .full tdataBytes libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false)) ctx
        (initTpSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs)) :
    AbiCallOk onExit (pl.atomAddr init_tlsAtom.id) ctx
      (staticInitTlsMmapOomSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        filesz memsz align
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  have hBnd := static_init_tls_mmap_bounded_ok_of_ctx .gib64 onExit pl ctx
    oldTp phdrAddr phnum tdataVaddr tlsIdx filesz memsz align
    auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs
    hcode hgot hcopy hinit_tp
  have hFrm := AbiCallOk.frame (oomAllowed ∗ vaSlots 1) hBnd
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  let pgLen := Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat
  have hMint : (oomAllowed ∗ vaSlots 1) ⊢
      |==> (oomAllowed ∗ vaSlots 1 ∗ physMem pgLen ∗ vaSlotsAt .gib64 2) := by
    refine Entails.trans (oomAllowed_mint_vaSlots (k := 1) (by decide) 2) ?_
    refine Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _))
    rw [vaSlots_add 1 2, ← vaSlotsAt_gib64 2]
    refine Entails.trans (sepConj_mono_left _ (oomAllowed_mint_physMem pgLen)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
  have hCall := AbiCallOk.def_iff.mp hFrm rb cap hsp hle
  have hPre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (staticInitTlsMmapOomSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
          filesz memsz align auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes
          stackSzBs libcBs sysinfoDq sysinfoBs).pre rb) ⊢
      |==> (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ((staticInitTlsMmapBoundedSpec .gib64 pl oldTp phdrAddr phnum tdataVaddr tlsIdx
          filesz memsz align auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes
          stackSzBs libcBs sysinfoDq sysinfoBs).pre rb ∗ (oomAllowed ∗ vaSlots 1))) := by
    dsimp only [staticInitTlsMmapOomSpec, staticInitTlsMmapBoundedSpec]
    have hSlotEq : VaGranularity.gib64.slotBytes = 2 ^ 36 := rfl
    rw [hSlotEq]
    refine Entails.trans (Q := (oomAllowed ∗ vaSlots 1) ∗ _) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hMint) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
  refine Reaches.bupd_left hPre ?_
  refine Reaches.mono_post (fun pc' => ?_) hCall
  refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  dsimp only [AbiSpec.frame, staticInitTlsMmapOomSpec, staticInitTlsMmapBoundedSpec]
  sep_perm

/-- Symbol-level `.oomAllowed` large-`PT_TLS` `__init_tls` contract (`totSize > 336`). -/
theorem static_init_tls_mmap_oom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (filesz memsz align : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id)
    (hsym_copy : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hsym_init_tp : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set_tp : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_copy : pl.veneerAt init_tlsAtom.id 0x190 = none)
    (hven_memcpy : pl.veneerAt copy_tlsAtom.id 0x74 = none)
    (hven_init_tp : pl.veneerAt init_tlsAtom.id 0x194 = none)
    (hven_set_tp : pl.veneerAt init_tpAtom.id 0x18 = none)
    (hcode_init : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcode_copy : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hcode_tp : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hcode_set : ctx ⊢ CodeAtomLoaded set_thread_areaAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpySpec tdataDq (List.replicate filesz 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_tls") ctx
      (staticInitTlsMmapOomSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        filesz memsz align
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  apply static_init_tls_mmap_oom_ok_of_ctx onExit pl ctx
    oldTp phdrAddr phnum tdataVaddr tlsIdx filesz memsz align
    auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs
    hcode_init hgot
  · intro libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_copy]
    exact copy_tls_param_sym_ok (pl.atomAddr main_tlsAtom.id) tdataVaddr
      filesz (Pure.tlsModuleSize tdataVaddr memsz align).toNat align
      (Pure.tlsModuleOffset tdataVaddr align).toNat
      (Pure.tlsTotalSize tdataVaddr memsz align).toNat
      (Arm64.pageAlignUp (Pure.tlsTotalSize tdataVaddr memsz align).toNat)
      .full tdataDq .full tdataBytes libcBs'
      hsym_copy hven_memcpy hcode_copy hmemcpy
  · intro tdBs libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_init_tp]
    exact AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode_tp hcode_set))
      (init_tp_sym_ok oldTp tdBs libcBs' sysinfoDq sysinfoBs hsym_init_tp hsym_set_tp hven_set_tp)

end -- public section

end VerifiedLibraries.MuslRust
