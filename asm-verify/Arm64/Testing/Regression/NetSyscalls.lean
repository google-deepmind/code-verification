/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import Arm64.Trusted.Process

/-!
# Linux AArch64 Network & Socket Syscall Regression Tests

Kernel-checked conformance, error-path, fail-closed trap, and symbolic invariant tests for
`Arm64.Trusted.Syscalls.Net` (`socket`, `connect`, `sendto`, `recvfrom`, `setsockopt`, `getsockopt`,
`shutdown`), `decodeSockaddrIn?`, `SocketDesc.isPollable`, and `lseek` / `close` interaction with
`.socket` descriptors.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace Arm64.Testing.Regression.NetSyscalls

open Arm64

/-! ## Independent `struct sockaddr_in` Byte-List Oracle -/

/-- Independent 16-byte Linux `struct sockaddr_in` serializer (`sin_family = AF_INET = 2` in
    little-endian, `sin_port` and `sin_addr.s_addr` in network/big-endian byte order, followed by
    8 zero padding bytes). -/
@[expose] def sockaddrInBytes (addr : BitVec 32) (port : BitVec 16) : List (BitVec 8) :=
  [2#8, 0#8,
   port.extractLsb' 8 8, port.extractLsb' 0 8,
   addr.extractLsb' 24 8, addr.extractLsb' 16 8,
   addr.extractLsb' 8 8, addr.extractLsb' 0 8,
   0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]

/-- 16-byte `struct sockaddr_in`-shaped buffer with an arbitrary little-endian address family
    `fam` (for testing `AF_UNSPEC = 0` and non-`AF_INET` families such as `AF_INET6 = 10`). -/
def sockaddrFamBytes (fam : BitVec 16) (addr : BitVec 32) (port : BitVec 16) :
    List (BitVec 8) :=
  [fam.extractLsb' 0 8, fam.extractLsb' 8 8,
   port.extractLsb' 8 8, port.extractLsb' 0 8,
   addr.extractLsb' 24 8, addr.extractLsb' 16 8,
   addr.extractLsb' 8 8, addr.extractLsb' 0 8,
   0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]

/-- Concrete `decide +kernel` checks for `sockaddrInBytes`, `decodeSockaddrIn?`, and
    `SocketDesc.isPollable`. -/
def checkSockaddrOracle : Bool :=
  let loBytes := sockaddrInBytes 0x7f000001#32 8080#16
  let webBytes := sockaddrInBytes 0x0a010203#32 443#16
  loBytes.length == 16 &&
  loBytes == [0x02#8, 0x00#8, 0x1f#8, 0x90#8, 0x7f#8, 0x00#8, 0x00#8, 0x01#8,
              0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] &&
  decodeSockaddrIn? loBytes == some { addr := 0x7f000001#32, port := 8080#16 } &&
  decodeSockaddrIn? webBytes == some { addr := 0x0a010203#32, port := 443#16 } &&
  decodeSockaddrIn? (loBytes.take 15) == none &&
  decodeSockaddrIn? (loBytes ++ [0#8]) == none &&
  decodeSockaddrIn? (sockaddrFamBytes 0#16 0x7f000001#32 8080#16) == none &&
  decodeSockaddrIn? (sockaddrFamBytes 10#16 0x7f000001#32 8080#16) == none &&
  (SocketDesc.unix .stream).isPollable == true &&
  (SocketDesc.unix .dgram).isPollable == true &&
  (SocketDesc.inet .stream (.connected { addr := 0x7f000001#32, port := 80#16 })).isPollable == true &&
  (SocketDesc.inet .dgram (.connected { addr := 0x7f000001#32, port := 53#16 })).isPollable == true &&
  (SocketDesc.inet .stream .unconnected).isPollable == false &&
  (SocketDesc.inet .stream (.connecting { addr := 0x7f000001#32, port := 80#16 })).isPollable == false &&
  (SocketDesc.inet .dgram (.connecting { addr := 0x7f000001#32, port := 53#16 })).isPollable == false &&
  (SocketDesc.inet .stream (.connectFailed { addr := 0x7f000001#32, port := 80#16 })).isPollable == false

theorem sockaddr_oracle_ok : checkSockaddrOracle = true := by
  decide +kernel

/-- Universal proof that an in-progress `.connecting` IPv4 socket is never pollable. -/
theorem isPollable_connecting_false (st : SocketType) (peer : SockaddrIn) :
    (SocketDesc.inet st (.connecting peer)).isPollable = false := by
  cases st <;> rfl

/-- Universal round-trip proof: `decodeSockaddrIn?` recovers `(addr, port)` from `sockaddrInBytes`
    for every IPv4 address and port. -/
theorem decodeSockaddrIn?_sockaddrInBytes (addr : BitVec 32) (port : BitVec 16) :
    decodeSockaddrIn? (sockaddrInBytes addr port) = some { addr := addr, port := port } := by
  unfold decodeSockaddrIn? sockaddrInBytes
  split
  · simp only [word16OfBytesBE, word32OfBytesBE, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    congr 1
    congr 1
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      by_cases h1 : k < 8
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : k - 8 < 8
        · have heq : 8 + (k - 8) = k := by omega
          simp [h2, heq]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : k - 8 - 8 < 8
          · have heq : 16 + (k - 8 - 8) = k := by omega
            simp [h3, heq]
          · have h4 : k - 8 - 8 - 8 < 8 := by omega
            have heq : 24 + (k - 8 - 8 - 8) = k := by omega
            simp [h3, h4, heq]
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      by_cases h1 : k < 8
      · simp [h1]
      · have h16 : k - 8 < 8 := by omega
        have heq : 8 + (k - 8) = k := by omega
        simp [h1, h16, heq]
  · rename_i hneg
    exfalso
    apply hneg
    simp only [List.length, word16OfBytesLE, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    decide

/-! ## Shared State and Memory Builders -/

def memOfRegions (regions : List Snapshot.Region) : Memory :=
  ⟨Snapshot.cellAt regions⟩

def mkState (mem : Memory := Mem.empty) (os : LinuxOsState := {})
    (x0 x1 x2 x3 x4 x5 : BitVec 64 := 0#64) : State :=
  let s0 : State := { pc := 0x1000#64, mem := mem, os := os }
  ((((((s0.writeReg64 .x0 x0).writeReg64 .x1 x1).writeReg64 .x2 x2).writeReg64 .x3 x3).writeReg64
    .x4 x4).writeReg64 .x5 x5)

def isExceptionStatus : ExecStatus → Bool
  | .Exception _ => true
  | _            => false

def stdioDesc (mode : FdAccessMode) : FdEntry :=
  { accMode := mode, kind := .stdio }

def fsWithStdio : FsState :=
  (({} : FsState).setFd 0#64 (some (stdioDesc .rdonly)))
    |>.setFd 1#64 (some (stdioDesc .wronly))
    |>.setFd 2#64 (some (stdioDesc .wronly))

def regFileDesc : FdEntry :=
  { ino := 2, accMode := .rdwr, kind := .localFile }

def sockDescEntry (sd : SocketDesc) (nonblock : Bool := false) : FdEntry :=
  { ino := 0, accMode := .rdwr, nonblock := nonblock, kind := .socket sd }

def samplePeer : SockaddrIn :=
  { addr := 0x7f000001#32, port := 8080#16 }

def sampleAddrPtr : BitVec 64 := 0x20000#64
def sampleBufPtr  : BitVec 64 := 0x21000#64
def sampleLenPtr  : BitVec 64 := 0x22000#64
def sampleOptPtr  : BitVec 64 := 0x23000#64

/-! ## `execSocket` (`SYS_SOCKET = 198`) `decide +kernel` Suites -/

/-- Positive `execSocket` suite: `AF_INET` (`SOCK_STREAM` with proto `0`/`6`, `SOCK_DGRAM` with
    proto `0`/`17`), `AF_UNIX` (`SOCK_STREAM`/`SOCK_DGRAM`/`SOCK_SEQPACKET` with proto `0`/`1`),
    and `O_CLOEXEC`/`O_NONBLOCK` flag combinations. -/
def checkExecSocketPositive : Bool :=
  let os0 : LinuxOsState := { fs := fsWithStdio }
  let inetStream0 := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64)
    (SOCK_STREAM.zeroExtend 64) 0#64)
  let inetStreamTcp := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64)
    ((SOCK_STREAM ||| O_CLOEXEC_W32).zeroExtend 64) 6#64)
  let inetDgram0 := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64)
    ((SOCK_DGRAM ||| O_NONBLOCK_W32).zeroExtend 64) 0#64)
  let inetDgramUdp := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64)
    ((SOCK_DGRAM ||| O_CLOEXEC_W32 ||| O_NONBLOCK_W32).zeroExtend 64) 17#64)
  let unixStream := execSocket (mkState Mem.empty os0 (AF_UNIX.zeroExtend 64)
    (SOCK_STREAM.zeroExtend 64) 0#64)
  let unixDgram := execSocket (mkState Mem.empty os0 (AF_UNIX.zeroExtend 64)
    (SOCK_DGRAM.zeroExtend 64) (AF_UNIX.zeroExtend 64))
  let unixSeq := execSocket (mkState Mem.empty os0 (AF_UNIX.zeroExtend 64)
    ((SOCK_SEQPACKET ||| O_CLOEXEC_W32).zeroExtend 64) 0#64)
  let emptySkipStdio := execSocket (mkState Mem.empty {} (AF_INET.zeroExtend 64)
    (SOCK_STREAM.zeroExtend 64) 0#64)
  let closedStdioSlot0 := execSocket (mkState Mem.empty { fs := ({} : FsState).setStdioClosed 0b111#3 }
    (AF_INET.zeroExtend 64) (SOCK_STREAM.zeroExtend 64) 0#64)
  inetStream0.status == .Running && inetStream0.pc == 0x1004#64 &&
  inetStream0.readReg64 .x0 == 3#64 &&
  inetStream0.os.fs.fds 3#64 == some
    { ino := 0, accMode := .rdwr, cloexec := false, nonblock := false,
      kind := .socket (.inet .stream .unconnected) } &&
  inetStreamTcp.status == .Running && inetStreamTcp.readReg64 .x0 == 3#64 &&
  inetStreamTcp.os.fs.fds 3#64 == some
    { ino := 0, accMode := .rdwr, cloexec := true, nonblock := false,
      kind := .socket (.inet .stream .unconnected) } &&
  inetDgram0.status == .Running && inetDgram0.readReg64 .x0 == 3#64 &&
  inetDgram0.os.fs.fds 3#64 == some
    { ino := 0, accMode := .rdwr, cloexec := false, nonblock := true,
      kind := .socket (.inet .dgram .unconnected) } &&
  inetDgramUdp.status == .Running && inetDgramUdp.readReg64 .x0 == 3#64 &&
  inetDgramUdp.os.fs.fds 3#64 == some
    { ino := 0, accMode := .rdwr, cloexec := true, nonblock := true,
      kind := .socket (.inet .dgram .unconnected) } &&
  unixStream.status == .Running && unixStream.readReg64 .x0 == 3#64 &&
  unixStream.os.fs.fds 3#64 == some
    { ino := 0, accMode := .rdwr, cloexec := false, nonblock := false,
      kind := .socket (.unix .stream) } &&
  unixDgram.status == .Running && unixDgram.readReg64 .x0 == 3#64 &&
  unixDgram.os.fs.fds 3#64 == some
    { ino := 0, accMode := .rdwr, cloexec := false, nonblock := false,
      kind := .socket (.unix .dgram) } &&
  unixSeq.status == .Running && unixSeq.readReg64 .x0 == 3#64 &&
  unixSeq.os.fs.fds 3#64 == some
    { ino := 0, accMode := .rdwr, cloexec := true, nonblock := false,
      kind := .socket (.unix .seqpacket) } &&
  emptySkipStdio.status == .Running && emptySkipStdio.readReg64 .x0 == 3#64 &&
  emptySkipStdio.os.fs.fds 3#64 == some
    { ino := 0, accMode := .rdwr, cloexec := false, nonblock := false,
      kind := .socket (.inet .stream .unconnected) } &&
  closedStdioSlot0.status == .Running && closedStdioSlot0.readReg64 .x0 == 0#64 &&
  closedStdioSlot0.os.fs.fds 0#64 == some
    { ino := 0, accMode := .rdwr, cloexec := false, nonblock := false,
      kind := .socket (.inet .stream .unconnected) }

theorem execSocket_positive_ok : checkExecSocketPositive = true := by
  decide +kernel

/-- Negative errno suite for `execSocket`: `-EMFILE`, `-EAFNOSUPPORT`, `-ESOCKTNOSUPPORT`,
    `-EPROTONOSUPPORT`, and `-EINVAL` (bad type flags, `baseType >= 11`, bad `AF_INET` proto). -/
def checkExecSocketErrors : Bool :=
  let osFull : LinuxOsState := {
    fs := {
      proc := { fds := fun _ => some { ofd := 0 } }
      kernel := { ofds := fun _ => some regFileDesc.toOfd }
    }
  }
  let os0 : LinuxOsState := { fs := fsWithStdio }
  let emfile := execSocket (mkState Mem.empty osFull (AF_INET.zeroExtend 64)
    (SOCK_STREAM.zeroExtend 64) 0#64)
  let afUnspec := execSocket (mkState Mem.empty os0 0#64 (SOCK_STREAM.zeroExtend 64) 0#64)
  let afNeg := execSocket (mkState Mem.empty os0 (-1#64) (SOCK_STREAM.zeroExtend 64) 0#64)
  let afMax := execSocket (mkState Mem.empty os0 46#64 (SOCK_STREAM.zeroExtend 64) 0#64)
  let badFlags := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64)
    ((SOCK_STREAM ||| 0x100#32).zeroExtend 64) 0#64)
  let badBaseType := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64) 11#64 0#64)
  let badProtoNeg := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64)
    (SOCK_STREAM.zeroExtend 64) (-1#64))
  let badProtoMax := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64)
    (SOCK_STREAM.zeroExtend 64) 263#64)
  let inetSockt := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64) 4#64 0#64)
  let unixSockt := execSocket (mkState Mem.empty os0 (AF_UNIX.zeroExtend 64) 4#64 0#64)
  let inetStreamWrongProto := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64)
    (SOCK_STREAM.zeroExtend 64) 17#64)
  let inetDgramWrongProto := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64)
    (SOCK_DGRAM.zeroExtend 64) 6#64)
  let unixWrongProto := execSocket (mkState Mem.empty os0 (AF_UNIX.zeroExtend 64)
    (SOCK_STREAM.zeroExtend 64) 6#64)
  emfile.status == .Running && emfile.readReg64 .x0 == -EMFILE &&
  afUnspec.status == .Running && afUnspec.readReg64 .x0 == -EAFNOSUPPORT &&
  afNeg.status == .Running && afNeg.readReg64 .x0 == -EAFNOSUPPORT &&
  afMax.status == .Running && afMax.readReg64 .x0 == -EAFNOSUPPORT &&
  badFlags.status == .Running && badFlags.readReg64 .x0 == -EINVAL &&
  badBaseType.status == .Running && badBaseType.readReg64 .x0 == -EINVAL &&
  badProtoNeg.status == .Running && badProtoNeg.readReg64 .x0 == -EINVAL &&
  badProtoMax.status == .Running && badProtoMax.readReg64 .x0 == -EINVAL &&
  inetSockt.status == .Running && inetSockt.readReg64 .x0 == -ESOCKTNOSUPPORT &&
  unixSockt.status == .Running && unixSockt.readReg64 .x0 == -ESOCKTNOSUPPORT &&
  inetStreamWrongProto.status == .Running && inetStreamWrongProto.readReg64 .x0 == -EPROTONOSUPPORT &&
  inetDgramWrongProto.status == .Running && inetDgramWrongProto.readReg64 .x0 == -EPROTONOSUPPORT &&
  unixWrongProto.status == .Running && unixWrongProto.readReg64 .x0 == -EPROTONOSUPPORT

theorem execSocket_errors_ok : checkExecSocketErrors = true := by
  decide +kernel

/-- Fail-closed `.Exception` traps for unmodeled valid domains, socket types, and protocols in
    `execSocket`. -/
def checkExecSocketTraps : Bool :=
  let os0 : LinuxOsState := { fs := fsWithStdio }
  let trapInet6 := execSocket (mkState Mem.empty os0 10#64 (SOCK_STREAM.zeroExtend 64) 0#64)
  let trapDomain45 := execSocket (mkState Mem.empty os0 45#64 (SOCK_STREAM.zeroExtend 64) 0#64)
  let trapInetPacket := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64) 10#64 0#64)
  let trapInetRaw := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64) 3#64 0#64)
  let trapInetSeq := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64) 5#64 0#64)
  let trapInetDccp := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64) 6#64 0#64)
  let trapInetSctp := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64)
    (SOCK_STREAM.zeroExtend 64) 132#64)
  let trapInetMptcp := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64)
    (SOCK_STREAM.zeroExtend 64) 262#64)
  let trapInetIcmp := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64)
    (SOCK_DGRAM.zeroExtend 64) 1#64)
  let trapInetUdplite := execSocket (mkState Mem.empty os0 (AF_INET.zeroExtend 64)
    (SOCK_DGRAM.zeroExtend 64) 136#64)
  let trapUnixRaw := execSocket (mkState Mem.empty os0 (AF_UNIX.zeroExtend 64) 3#64 0#64)
  isExceptionStatus trapInet6.status &&
  isExceptionStatus trapDomain45.status &&
  isExceptionStatus trapInetPacket.status &&
  isExceptionStatus trapInetRaw.status &&
  isExceptionStatus trapInetSeq.status &&
  isExceptionStatus trapInetDccp.status &&
  isExceptionStatus trapInetSctp.status &&
  isExceptionStatus trapInetMptcp.status &&
  isExceptionStatus trapInetIcmp.status &&
  isExceptionStatus trapInetUdplite.status &&
  isExceptionStatus trapUnixRaw.status

theorem execSocket_traps_ok : checkExecSocketTraps = true := by
  decide +kernel

/-! ## `lseek` (`-ESPIPE`) and `close` on `.socket` Descriptors -/

/-- `lseek` returns `-ESPIPE` on both `AF_INET` and `AF_UNIX` sockets; `close` frees the slot
    with `0` and a subsequent `close` returns `-EBADF`. -/
def checkSocketLseekAndClose : Bool :=
  let fs0 := fsWithStdio
    |>.setFd 3#64 (some (sockDescEntry (.inet .stream .unconnected)))
    |>.setFd 4#64 (some (sockDescEntry (.unix .dgram)))
  let os0 : LinuxOsState := { fs := fs0 }
  let lseekInet := execLseek (mkState Mem.empty os0 3#64 0#64 (SEEK_CUR.zeroExtend 64))
  let lseekUnix := execLseek (mkState Mem.empty os0 4#64 0#64 (SEEK_SET.zeroExtend 64))
  let close1 := execClose (mkState Mem.empty os0 3#64)
  let close2 := execClose (mkState Mem.empty close1.os 3#64)
  lseekInet.status == .Running && lseekInet.readReg64 .x0 == -ESPIPE &&
  lseekUnix.status == .Running && lseekUnix.readReg64 .x0 == -ESPIPE &&
  close1.status == .Running && close1.pc == 0x1004#64 && close1.readReg64 .x0 == 0#64 &&
  close1.os.fs.fds 3#64 == none &&
  close1.os.fs.fds 4#64 == some (sockDescEntry (.unix .dgram)) &&
  close2.status == .Running && close2.readReg64 .x0 == -EBADF

theorem socket_lseek_and_close_ok : checkSocketLseekAndClose = true := by
  decide +kernel

/-! ## Deterministic Paths of `connect`, `sendto`, `recvfrom`, `getsockopt`, `shutdown` -/

/-- Shared fixture OS state with:
    - `fd 3`: regular file (`.localFile`)
    - `fd 4`: unconnected `AF_INET` `SOCK_STREAM` (blocking)
    - `fd 5`: connected `AF_INET` `SOCK_STREAM` (peer `127.0.0.1:8080`)
    - `fd 6`: unconnected `AF_INET` `SOCK_DGRAM`
    - `fd 7`: connected `AF_INET` `SOCK_DGRAM` (peer `127.0.0.1:8080`)
    - `fd 8`: `AF_UNIX` `SOCK_STREAM`
    - `fd 9`: unconnected `AF_INET` `SOCK_STREAM` (non-blocking)
    - `fd 10`: connect-failed `AF_INET` `SOCK_STREAM` -/
def netFixtureOs : LinuxOsState :=
  let fs := fsWithStdio
    |>.setFd 3#64 (some regFileDesc)
    |>.setFd 4#64 (some (sockDescEntry (.inet .stream .unconnected)))
    |>.setFd 5#64 (some (sockDescEntry (.inet .stream (.connected samplePeer))))
    |>.setFd 6#64 (some (sockDescEntry (.inet .dgram .unconnected)))
    |>.setFd 7#64 (some (sockDescEntry (.inet .dgram (.connected samplePeer))))
    |>.setFd 8#64 (some (sockDescEntry (.unix .stream)))
    |>.setFd 9#64 (some (sockDescEntry (.inet .stream .unconnected) true))
    |>.setFd 10#64 (some (sockDescEntry (.inet .stream (.connectFailed samplePeer))))
  { fs := fs }

def netFixtureMem : Memory :=
  memOfRegions
    [{ start := sampleAddrPtr, perm := .rw, bytes := sockaddrInBytes samplePeer.addr samplePeer.port },
     { start := sampleBufPtr, perm := .rw, bytes := [0x61#8, 0x62#8, 0x63#8, 0x64#8] },
     { start := sampleLenPtr, perm := .rw, bytes := leBytes32 16#32 },
     { start := sampleOptPtr, perm := .rw, bytes := leBytes32 4#32 }]

def badFamMem : Memory :=
  memOfRegions
    [{ start := sampleAddrPtr, perm := .rw,
       bytes := sockaddrFamBytes 10#16 samplePeer.addr samplePeer.port }]

def zeroPortMem : Memory :=
  memOfRegions
    [{ start := sampleAddrPtr, perm := .rw, bytes := sockaddrInBytes samplePeer.addr 0#16 }]

def negLenMem : Memory :=
  memOfRegions
    [{ start := sampleLenPtr, perm := .rw, bytes := leBytes32 (-1#32) },
     { start := sampleOptPtr, perm := .rw, bytes := leBytes32 (-4#32) }]

def roOptMem : Memory :=
  memOfRegions
    [{ start := sampleLenPtr, perm := .ro, bytes := leBytes32 4#32 },
     { start := sampleOptPtr, perm := .ro, bytes := leBytes32 0#32 }]

/-- Deterministic `connect` error and trap paths (`-EBADF`, `-ENOTSOCK`, `-EINVAL`, `-EFAULT`,
    `-EISCONN`, `-EAFNOSUPPORT`, and `AF_UNIX` trap). -/
theorem connect_deterministic_paths_ok :
    (∀ s', execConnectRel (mkState netFixtureMem netFixtureOs (-1#64) sampleAddrPtr 16#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EBADF) ∧
    (∀ s', execConnectRel (mkState netFixtureMem netFixtureOs 99#64 sampleAddrPtr 16#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EBADF) ∧
    (∀ s', execConnectRel (mkState netFixtureMem netFixtureOs 3#64 sampleAddrPtr 16#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -ENOTSOCK) ∧
    (∀ s', execConnectRel (mkState netFixtureMem netFixtureOs 4#64 sampleAddrPtr (-1#64)) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EINVAL) ∧
    (∀ s', execConnectRel (mkState netFixtureMem netFixtureOs 4#64 sampleAddrPtr 129#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EINVAL) ∧
    (∀ s', execConnectRel (mkState netFixtureMem netFixtureOs 4#64 sampleAddrPtr 1#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EINVAL) ∧
    (∀ s', execConnectRel (mkState netFixtureMem netFixtureOs 4#64 sampleAddrPtr 8#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EINVAL) ∧
    (∀ s', execConnectRel (mkState Mem.empty netFixtureOs 4#64 sampleAddrPtr 16#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EFAULT) ∧
    (∀ s', execConnectRel (mkState netFixtureMem netFixtureOs 5#64 sampleAddrPtr 16#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EISCONN) ∧
    (∀ s', execConnectRel (mkState badFamMem netFixtureOs 4#64 sampleAddrPtr 16#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EAFNOSUPPORT) ∧
    (∀ s', execConnectRel (mkState netFixtureMem netFixtureOs 8#64 sampleAddrPtr 16#64) s' →
      isExceptionStatus s'.status = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro s' h; change s' = _ at h; subst h; decide +kernel)

/-- Positive relational witnesses for `execConnectRel`: synchronous `0`, non-blocking TCP
    `-EINPROGRESS` transitioning to `.connecting`, and synchronous `-ECONNREFUSED` updating state
    to `.connectFailed`. -/
theorem connect_relational_witnesses_ok :
    let sBlock := mkState netFixtureMem netFixtureOs 4#64 sampleAddrPtr 16#64
    let sNonblock := mkState netFixtureMem netFixtureOs 9#64 sampleAddrPtr 16#64
    let osConn4 := netFixtureOs.setFs (netFixtureOs.fs.setFd 4#64
      (some (sockDescEntry (.inet .stream (.connected samplePeer)))))
    let osFail4 := netFixtureOs.setFs (netFixtureOs.fs.setFd 4#64
      (some (sockDescEntry (.inet .stream (.connectFailed samplePeer)))))
    let osConnecting9 := netFixtureOs.setFs (netFixtureOs.fs.setFd 9#64
      (some (sockDescEntry (.inet .stream (.connecting samplePeer)) true)))
    execConnectRel sBlock (applySyscallResult sBlock (AsmCore.SyscallResult.retVal netFixtureMem osConn4 0#64)) ∧
    execConnectRel sBlock (applySyscallResult sBlock (AsmCore.SyscallResult.retVal netFixtureMem osFail4 (-ECONNREFUSED))) ∧
    execConnectRel sNonblock (applySyscallResult sNonblock (AsmCore.SyscallResult.retVal netFixtureMem osConnecting9 (-EINPROGRESS))) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨ECONNREFUSED, by unfold IsSocketErrno; simp, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

/-- Deterministic `sendto` paths: `-EFAULT` (VA limit / unreadable `destAddr`), `-EBADF`,
    `-ENOTSOCK`, `-EINVAL` (bad `addrlen`, port 0), `-EMSGSIZE` (`65536` and `65508`),
    `-EDESTADDRREQ` (`-89`), `SIGPIPE` (`SIG_DFL` -> `.Signaled 13#7`), `MSG_NOSIGNAL` -> `-EPIPE`,
    `SIG_IGN` -> `-EPIPE`, and blocked `SIGPIPE` -> `.Exception`. -/
theorem sendto_deterministic_paths_ok :
    let osSigIgn := netFixtureOs.setSigAction 13#32 { handler := 1#64 }
    let osSigBlocked := netFixtureOs.setSigMask (1#64 <<< 12)
    (∀ s', execSendtoRel (mkState netFixtureMem netFixtureOs 5#64 (1#64 <<< 50) 4#64 0#64 0#64 0#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EFAULT) ∧
    (∀ s', execSendtoRel (mkState netFixtureMem netFixtureOs (-1#64) sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EBADF) ∧
    (∀ s', execSendtoRel (mkState netFixtureMem netFixtureOs 3#64 sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -ENOTSOCK) ∧
    (∀ s', execSendtoRel (mkState netFixtureMem netFixtureOs 6#64 sampleBufPtr 4#64 0#64 sampleAddrPtr 129#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EINVAL) ∧
    (∀ s', execSendtoRel (mkState Mem.empty netFixtureOs 6#64 sampleBufPtr 4#64 0#64 sampleAddrPtr 16#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EFAULT) ∧
    (∀ s', execSendtoRel (mkState netFixtureMem netFixtureOs 6#64 sampleBufPtr 65536#64 0#64 0#64 0#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EMSGSIZE) ∧
    (∀ s', execSendtoRel (mkState netFixtureMem netFixtureOs 7#64 sampleBufPtr 65508#64 0#64 0#64 0#64) s' →
      s'.status = .Running ∧ ∃ e, (IsSocketErrno e ∨ e = ENOTCONN) ∧ s'.readReg64 .x0 = -e) ∧
    (∀ s', execSendtoRel (mkState netFixtureMem netFixtureOs 6#64 sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EDESTADDRREQ) ∧
    (∀ s', execSendtoRel (mkState zeroPortMem netFixtureOs 6#64 sampleBufPtr 4#64 0#64 sampleAddrPtr 16#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EINVAL) ∧
    (∀ s', execSendtoRel (mkState netFixtureMem netFixtureOs 4#64 sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      s'.status = .Signaled 13#7) ∧
    (∀ s', execSendtoRel (mkState netFixtureMem netFixtureOs 4#64 sampleBufPtr 4#64 (MSG_NOSIGNAL.zeroExtend 64) 0#64 0#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EPIPE) ∧
    (∀ s', execSendtoRel (mkState netFixtureMem osSigIgn 4#64 sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EPIPE) ∧
    (∀ s', execSendtoRel (mkState netFixtureMem osSigBlocked 4#64 sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      isExceptionStatus s'.status = true) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h
    rcases h with ⟨e, he, hEq⟩
    subst hEq
    exact ⟨rfl, e, he, by
      simp [AsmCore.SyscallResult.retVal, CpuState.readReg64, RegFile.read, RegFile.write]⟩
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel

/-- Deterministic `recvfrom` error and trap paths: `-EFAULT` (VA limit), `-EBADF`, `-ENOTSOCK`,
    `-ENOTCONN` (unconnected and error-cleared failed TCP sockets), and `MSG_TRUNC` on stream trap. -/
theorem recvfrom_deterministic_paths_ok :
    let osFailedCleared := netFixtureOs.setFs (netFixtureOs.fs.setFd 10#64
      (some { sockDescEntry (.inet .stream (.connectFailed samplePeer)) with sockErrCleared := true }))
    (∀ s', execRecvfromRel (mkState netFixtureMem netFixtureOs 5#64 (1#64 <<< 50) 4#64 0#64 0#64 0#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EFAULT) ∧
    (∀ s', execRecvfromRel (mkState netFixtureMem netFixtureOs (-1#64) sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EBADF) ∧
    (∀ s', execRecvfromRel (mkState netFixtureMem netFixtureOs 3#64 sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -ENOTSOCK) ∧
    (∀ s', execRecvfromRel (mkState netFixtureMem netFixtureOs 4#64 sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -ENOTCONN) ∧
    (∀ s', execRecvfromRel (mkState netFixtureMem osFailedCleared 10#64 sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -ENOTCONN) ∧
    (∀ s', execRecvfromRel (mkState netFixtureMem netFixtureOs 5#64 sampleBufPtr 4#64 (MSG_TRUNC.zeroExtend 64) 0#64 0#64) s' →
      isExceptionStatus s'.status = true) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro s' h; change s' = _ at h; subst h; decide +kernel)

/-- Positive relational witness for `execRecvfromRel` on connected `AF_INET` `SOCK_DGRAM`: verifies
    that `sockaddrInBytes samplePeer.addr samplePeer.port` is written to `srcAddr` and `16` to
    `*addrlenPtr`, and that `MSG_TRUNC` reports original datagram length while writing `len'`. -/
theorem recvfrom_dgram_srcaddr_and_trunc_ok :
    let sIn := mkState netFixtureMem netFixtureOs 7#64 sampleBufPtr 4#64
      (MSG_TRUNC.zeroExtend 64) sampleAddrPtr sampleLenPtr
    let outMem := ((netFixtureMem.writeBytes sampleBufPtr [0xde#8, 0xad#8, 0xbe#8, 0xef#8]).writeBytes
      sampleLenPtr (leBytes32 16#32)).writeBytes sampleAddrPtr (sockaddrInBytes samplePeer.addr samplePeer.port)
    let sOut := applySyscallResult sIn (AsmCore.SyscallResult.retVal outMem netFixtureOs 10#64)
    execRecvfromRel sIn sOut ∧
    sOut.mem.readBytes sampleAddrPtr 16 = sockaddrInBytes samplePeer.addr samplePeer.port ∧
    sOut.mem.read32 sampleLenPtr = 16#32 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact Or.inl ⟨10, [0xde#8, 0xad#8, 0xbe#8, 0xef#8], by decide +kernel, rfl⟩
  · decide +kernel
  · decide +kernel

/-- Deterministic `getsockopt` paths (`-EBADF`, `-ENOTSOCK`, `-EFAULT`, `-EINVAL`, and unmodeled
    option trap) plus a positive `(SOL_SOCKET, SO_ERROR)` witness. -/
theorem getsockopt_paths_ok :
    let sOk := mkState netFixtureMem netFixtureOs 5#64 (SOL_SOCKET.zeroExtend 64)
      (SO_ERROR.zeroExtend 64) sampleOptPtr sampleLenPtr
    let memOk := (netFixtureMem.writeBytes sampleOptPtr (leBytes32 0#32)).writeBytes
      sampleLenPtr (leBytes32 4#32)
    (∀ s', execGetsockoptRel (mkState netFixtureMem netFixtureOs (-1#64) (SOL_SOCKET.zeroExtend 64) (SO_ERROR.zeroExtend 64) sampleOptPtr sampleLenPtr) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EBADF) ∧
    (∀ s', execGetsockoptRel (mkState netFixtureMem netFixtureOs 3#64 (SOL_SOCKET.zeroExtend 64) (SO_ERROR.zeroExtend 64) sampleOptPtr sampleLenPtr) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -ENOTSOCK) ∧
    (∀ s', execGetsockoptRel (mkState Mem.empty netFixtureOs 5#64 (SOL_SOCKET.zeroExtend 64) (SO_ERROR.zeroExtend 64) sampleOptPtr sampleLenPtr) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EFAULT) ∧
    (∀ s', execGetsockoptRel (mkState negLenMem netFixtureOs 5#64 (SOL_SOCKET.zeroExtend 64) (SO_ERROR.zeroExtend 64) sampleOptPtr sampleLenPtr) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EINVAL) ∧
    (∀ s', execGetsockoptRel (mkState roOptMem netFixtureOs 5#64 (SOL_SOCKET.zeroExtend 64) (SO_ERROR.zeroExtend 64) sampleOptPtr sampleLenPtr) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EFAULT) ∧
    (∀ s', execGetsockoptRel (mkState netFixtureMem netFixtureOs 5#64 (SOL_SOCKET.zeroExtend 64) 2#64 sampleOptPtr sampleLenPtr) s' →
      isExceptionStatus s'.status = true) ∧
    execGetsockoptRel sOk (applySyscallResult sOk (AsmCore.SyscallResult.retVal memOk netFixtureOs 0#64)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · exact ⟨0#32, Or.inl rfl, rfl⟩

/-! ## `execSetsockopt` (`SYS_SETSOCKOPT = 208`) `decide +kernel` Suite -/

/-- Comprehensive `setsockopt` conformance, error-precedence, and fail-closed trap suite:
    - `SOL_SOCKET` + `SO_BROADCAST`/`SO_SNDBUF`/`SO_RCVBUF` (`optlen >= 4`) and `SO_LINGER`
      (`optlen >= 8`) returning `0` on `AF_INET` and `AF_UNIX` sockets;
    - `-EBADF` on negative/closed fd, `-ENOTSOCK` on non-socket fd;
    - `-EINVAL` on negative `optlen` (preceding option check), short `optlen < 4`, and
      `SO_LINGER` with `4 <= optlen < 8`;
    - `-EFAULT` on unreadable `optval` (including 4-byte-only buffer for 8-byte `SO_LINGER`);
    - `.Exception` trap on unmodeled `(level, optname)` and `.custom` fd. -/
def checkExecSetsockopt : Bool :=
  let optVal8Ptr : BitVec 64 := 0x24000#64
  let optVal4Ptr : BitVec 64 := 0x25000#64
  let memOpt := memOfRegions
    [{ start := optVal8Ptr, perm := .ro, bytes := leBytes32 1#32 ++ leBytes32 5#32 },
     { start := optVal4Ptr, perm := .ro, bytes := leBytes32 1#32 }]
  let osWithCustom : LinuxOsState :=
    { fs := netFixtureOs.fs.setFd 11#64 (some { accMode := .rdwr, kind := .custom 0 }) }
  let sol := SOL_SOCKET.zeroExtend 64
  let sBcastOk  := execSetsockopt (mkState memOpt netFixtureOs 4#64 sol (SO_BROADCAST.zeroExtend 64) optVal4Ptr 4#64)
  let sSndbufOk := execSetsockopt (mkState memOpt netFixtureOs 5#64 sol (SO_SNDBUF.zeroExtend 64) optVal4Ptr 4#64)
  let sRcvbufOk := execSetsockopt (mkState memOpt netFixtureOs 8#64 sol (SO_RCVBUF.zeroExtend 64) optVal8Ptr 8#64)
  let sLingerOk := execSetsockopt (mkState memOpt netFixtureOs 5#64 sol (SO_LINGER.zeroExtend 64) optVal8Ptr 8#64)
  let sLinger16 := execSetsockopt (mkState memOpt netFixtureOs 5#64 sol (SO_LINGER.zeroExtend 64) optVal8Ptr 16#64)
  let sNegFd    := execSetsockopt (mkState memOpt netFixtureOs (-1#64) sol (SO_BROADCAST.zeroExtend 64) optVal4Ptr 4#64)
  let sClosedFd := execSetsockopt (mkState memOpt netFixtureOs 99#64 sol (SO_BROADCAST.zeroExtend 64) optVal4Ptr 4#64)
  let sNotSock  := execSetsockopt (mkState memOpt netFixtureOs 3#64 sol (SO_BROADCAST.zeroExtend 64) optVal4Ptr 4#64)
  let sNegLen   := execSetsockopt (mkState memOpt netFixtureOs 4#64 sol 999#64 optVal4Ptr (-1#64))
  let sShort0   := execSetsockopt (mkState memOpt netFixtureOs 4#64 sol (SO_BROADCAST.zeroExtend 64) optVal4Ptr 0#64)
  let sShort3   := execSetsockopt (mkState memOpt netFixtureOs 4#64 sol (SO_SNDBUF.zeroExtend 64) optVal4Ptr 3#64)
  let sLingSh4  := execSetsockopt (mkState memOpt netFixtureOs 4#64 sol (SO_LINGER.zeroExtend 64) optVal8Ptr 4#64)
  let sLingSh7  := execSetsockopt (mkState memOpt netFixtureOs 4#64 sol (SO_LINGER.zeroExtend 64) optVal8Ptr 7#64)
  let sEfUnmap  := execSetsockopt (mkState Mem.empty netFixtureOs 4#64 sol (SO_BROADCAST.zeroExtend 64) optVal4Ptr 4#64)
  let sEfLing4  := execSetsockopt (mkState memOpt netFixtureOs 4#64 sol (SO_LINGER.zeroExtend 64) optVal4Ptr 8#64)
  let sEfVaLim  := execSetsockopt (mkState memOpt netFixtureOs 4#64 sol (SO_RCVBUF.zeroExtend 64) (1#64 <<< 50) 4#64)
  let sTrapOpt  := execSetsockopt (mkState memOpt netFixtureOs 4#64 sol 2#64 optVal4Ptr 4#64)
  let sTrapLvl  := execSetsockopt (mkState memOpt netFixtureOs 4#64 6#64 1#64 optVal4Ptr 4#64)
  let sTrapCust := execSetsockopt (mkState memOpt osWithCustom 11#64 sol (SO_BROADCAST.zeroExtend 64) optVal4Ptr 4#64)
  SYS_SETSOCKOPT == 208#64 &&
  EDESTADDRREQ == 89#64 &&
  SHUT_RD == 0#32 && SHUT_WR == 1#32 && SHUT_RDWR == 2#32 &&
  sBcastOk.status == .Running && sBcastOk.pc == 0x1004#64 && sBcastOk.readReg64 .x0 == 0#64 &&
  sSndbufOk.status == .Running && sSndbufOk.readReg64 .x0 == 0#64 &&
  sRcvbufOk.status == .Running && sRcvbufOk.readReg64 .x0 == 0#64 &&
  sLingerOk.status == .Running && sLingerOk.readReg64 .x0 == 0#64 &&
  sLinger16.status == .Running && sLinger16.readReg64 .x0 == 0#64 &&
  sNegFd.status == .Running && sNegFd.readReg64 .x0 == -EBADF &&
  sClosedFd.status == .Running && sClosedFd.readReg64 .x0 == -EBADF &&
  sNotSock.status == .Running && sNotSock.readReg64 .x0 == -ENOTSOCK &&
  sNegLen.status == .Running && sNegLen.readReg64 .x0 == -EINVAL &&
  sShort0.status == .Running && sShort0.readReg64 .x0 == -EINVAL &&
  sShort3.status == .Running && sShort3.readReg64 .x0 == -EINVAL &&
  sLingSh4.status == .Running && sLingSh4.readReg64 .x0 == -EINVAL &&
  sLingSh7.status == .Running && sLingSh7.readReg64 .x0 == -EINVAL &&
  sEfUnmap.status == .Running && sEfUnmap.readReg64 .x0 == -EFAULT &&
  sEfLing4.status == .Running && sEfLing4.readReg64 .x0 == -EFAULT &&
  sEfVaLim.status == .Running && sEfVaLim.readReg64 .x0 == -EFAULT &&
  isExceptionStatus sTrapOpt.status &&
  isExceptionStatus sTrapLvl.status &&
  isExceptionStatus sTrapCust.status

theorem execSetsockopt_ok : checkExecSetsockopt = true := by
  decide +kernel

/-- Deterministic `shutdown` paths (`-EBADF`, `-ENOTSOCK`, `-EINVAL`, `-ENOTCONN` on unconnected
    and failed `AF_INET`, deterministic `0` on `AF_UNIX`) and connected `AF_INET` witnesses. -/
theorem shutdown_paths_ok :
    let sConn := mkState netFixtureMem netFixtureOs 5#64 (SHUT_RDWR.zeroExtend 64)
    let osConnShut := netFixtureOs.setFs (netFixtureOs.fs.setFd 5#64
      (some { sockDescEntry (.inet .stream (.connected samplePeer)) with sockRcvShutdown := true }))
    (∀ s', execShutdownRel (mkState netFixtureMem netFixtureOs (-1#64) (SHUT_RDWR.zeroExtend 64)) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EBADF) ∧
    (∀ s', execShutdownRel (mkState netFixtureMem netFixtureOs 99#64 (SHUT_RDWR.zeroExtend 64)) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EBADF) ∧
    (∀ s', execShutdownRel (mkState netFixtureMem netFixtureOs 3#64 (SHUT_RDWR.zeroExtend 64)) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -ENOTSOCK) ∧
    (∀ s', execShutdownRel (mkState netFixtureMem netFixtureOs 5#64 3#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EINVAL) ∧
    (∀ s', execShutdownRel (mkState netFixtureMem netFixtureOs 5#64 (-1#64)) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -EINVAL) ∧
    (∀ s', execShutdownRel (mkState netFixtureMem netFixtureOs 4#64 (SHUT_WR.zeroExtend 64)) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -ENOTCONN) ∧
    (∀ s', execShutdownRel (mkState netFixtureMem netFixtureOs 10#64 (SHUT_RD.zeroExtend 64)) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -ENOTCONN) ∧
    (∀ s', execShutdownRel (mkState netFixtureMem netFixtureOs 8#64 (SHUT_RDWR.zeroExtend 64)) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = 0#64) ∧
    execShutdownRel sConn (applySyscallResult sConn (AsmCore.SyscallResult.retVal netFixtureMem osConnShut 0#64)) ∧
    execShutdownRel sConn (applySyscallResult sConn (AsmCore.SyscallResult.retVal netFixtureMem osConnShut (-ENOTCONN))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Universal Symbolic Proofs -/

/-- Whenever `socket(domain, type, protocol)` receives type flags outside `O_CLOEXEC | O_NONBLOCK`,
    it deterministically returns `-EINVAL` without modifying memory or OS state. -/
theorem execSocket_bad_flags_einval (s : State)
    (hbad : (((s.readReg64 .x1).truncate 32 &&& ~~~0xf#32) &&&
        ~~~(O_CLOEXEC_W32 ||| O_NONBLOCK_W32)) != 0#32) :
    execSocket s = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) := by
  unfold execSocket AsmCore.execSocket
  dsimp only [arm64Args]
  rw [hbad]
  rfl

/-- Whenever `shutdown(fd, how)` targets an open `.socket` descriptor with `how ∉ {SHUT_RD,
    SHUT_WR, SHUT_RDWR}`, the relation has the unique deterministic outcome `-EINVAL`. -/
theorem execShutdownRel_bad_how_einval (s s' : State) (desc : FdEntry) (sock : SocketDesc)
    (hnonneg : ((s.readReg64 .x0).truncate 32).slt 0#32 = false)
    (hfd : s.os.fs.fds (((s.readReg64 .x0).truncate 32).zeroExtend 64) = some desc)
    (hkind : desc.kind = .socket sock)
    (hhow : ((s.readReg64 .x1).truncate 32 != SHUT_RD &&
             (s.readReg64 .x1).truncate 32 != SHUT_WR &&
             (s.readReg64 .x1).truncate 32 != SHUT_RDWR) = true) :
    execShutdownRel s s' ↔
      s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) := by
  unfold execShutdownRel AsmCore.execShutdownRel
  dsimp only [arm64Args]
  have hlk : s.os.fs.lookupFd ((s.readReg64 .x0).truncate 32) =
      .ok (((s.readReg64 .x0).truncate 32).zeroExtend 64, desc) := by
    unfold FsState.lookupFd FsState.lookupFdSlot
    simp only [hnonneg, Bool.false_eq_true, ↓reduceIte]
    unfold FsState.fds at hfd
    cases h1 : s.os.fs.proc.fds (((s.readReg64 .x0).truncate 32).zeroExtend 64) with
    | none => simp [h1] at hfd
    | some slot =>
      rw [h1] at hfd
      cases h2 : s.os.fs.kernel.ofds slot.ofd with
      | none => simp [h2] at hfd
      | some ofd =>
        simp only [Option.bind_some, h2, Option.map_some, Option.some.injEq] at hfd
        simp only [h2, hfd]
  rw [hlk]
  simp only [hkind, hhow, ↓reduceIte]

private theorem ite_mem (c : Prop) [Decidable c] (a b : AsmCore.SyscallResult) :
    (if c then a else b).mem = if c then a.mem else b.mem := by
  split <;> rfl

/-- `execSocket` never modifies user-space memory `s.mem` on any success, error, or trap path. -/
theorem execSocket_preserves_mem (s : State) : (execSocket s).mem = s.mem := by
  unfold execSocket AsmCore.execSocket
  dsimp only [arm64Args, applySyscallResult]
  cases s.os.fs.allocFdFrom 0 <;>
    simp only [ite_mem, AsmCore.SyscallResult.retVal, AsmCore.SyscallResult.trap, ite_self]

private theorem ite_os (c : Prop) [Decidable c] (a b : AsmCore.SyscallResult) :
    (if c then a else b).os = if c then a.os else b.os := by
  split <;> rfl

/-- `execSetsockopt` never modifies user-space memory `s.mem` or `s.os` on any path. -/
theorem execSetsockopt_preserves_mem_and_os (s : State) :
    (execSetsockopt s).mem = s.mem ∧ (execSetsockopt s).os = s.os := by
  unfold execSetsockopt AsmCore.execSetsockopt
  dsimp only [arm64Abi, arm64Args, applySyscallResult]
  cases s.os.fs.lookupFd ((s.readReg64 .x0).truncate 32) with
  | errno _ | trap _ => exact ⟨rfl, rfl⟩
  | ok pair =>
    rcases pair with ⟨_, desc⟩
    dsimp only
    cases desc.kind with
    | socket sock =>
      cases sock with
      | unix _ =>
        exact ⟨by simp only [ite_mem, AsmCore.SyscallResult.retVal, AsmCore.SyscallResult.trap, ite_self],
               by simp only [ite_os, AsmCore.SyscallResult.retVal, AsmCore.SyscallResult.trap, ite_self]⟩
      | inet _ st =>
        cases st <;>
          exact ⟨by simp only [ite_mem, AsmCore.SyscallResult.retVal, AsmCore.SyscallResult.trap, ite_self],
                 by simp only [ite_os, AsmCore.SyscallResult.retVal, AsmCore.SyscallResult.trap, ite_self]⟩
    | _ => exact ⟨rfl, rfl⟩

/-! ## In-Progress `connect` (`.connecting`) Transitions & Fail-Closed Traps -/

/-- `connect` returning `-EINPROGRESS`, `-EINTR`, or `-EAGAIN` transitions an unconnected IPv4
    socket to `.connecting peer` (rejecting `.connected` on `-EINPROGRESS` and `.connectFailed` on
    `-EINTR`/`-EAGAIN`), while definite errors such as `-ECONNREFUSED` transition to
    `.connectFailed peer` (rejecting `.connecting`). -/
theorem connect_in_progress_transitions_ok :
    let sBlock := mkState netFixtureMem netFixtureOs 4#64 sampleAddrPtr 16#64
    let sNonblock := mkState netFixtureMem netFixtureOs 9#64 sampleAddrPtr 16#64
    let sDgram := mkState netFixtureMem netFixtureOs 6#64 sampleAddrPtr 16#64
    let osConn9 := netFixtureOs.setFs (netFixtureOs.fs.setFd 9#64
      (some (sockDescEntry (.inet .stream (.connected samplePeer)) true)))
    let osConnecting9 := netFixtureOs.setFs (netFixtureOs.fs.setFd 9#64
      (some (sockDescEntry (.inet .stream (.connecting samplePeer)) true)))
    let osConnecting4 := netFixtureOs.setFs (netFixtureOs.fs.setFd 4#64
      (some (sockDescEntry (.inet .stream (.connecting samplePeer)))))
    let osFail4 := netFixtureOs.setFs (netFixtureOs.fs.setFd 4#64
      (some (sockDescEntry (.inet .stream (.connectFailed samplePeer)))))
    let osConnecting6 := netFixtureOs.setFs (netFixtureOs.fs.setFd 6#64
      (some (sockDescEntry (.inet .dgram (.connecting samplePeer)))))
    execConnectRel sNonblock (applySyscallResult sNonblock (AsmCore.SyscallResult.retVal netFixtureMem osConnecting9 (-EINPROGRESS))) ∧
    execConnectRel sBlock (applySyscallResult sBlock (AsmCore.SyscallResult.retVal netFixtureMem osConnecting4 (-EINTR))) ∧
    execConnectRel sBlock (applySyscallResult sBlock (AsmCore.SyscallResult.retVal netFixtureMem osConnecting4 (-EAGAIN))) ∧
    execConnectRel sDgram (applySyscallResult sDgram (AsmCore.SyscallResult.retVal netFixtureMem osConnecting6 (-EINTR))) ∧
    execConnectRel sDgram (applySyscallResult sDgram (AsmCore.SyscallResult.retVal netFixtureMem osConnecting6 (-EAGAIN))) ∧
    execConnectRel sBlock (applySyscallResult sBlock (AsmCore.SyscallResult.retVal netFixtureMem osFail4 (-ECONNREFUSED))) ∧
    ¬ execConnectRel sNonblock (applySyscallResult sNonblock (AsmCore.SyscallResult.retVal netFixtureMem osConn9 (-EINPROGRESS))) ∧
    ¬ execConnectRel sBlock (applySyscallResult sBlock (AsmCore.SyscallResult.retVal netFixtureMem osFail4 (-EINTR))) ∧
    ¬ execConnectRel sBlock (applySyscallResult sBlock (AsmCore.SyscallResult.retVal netFixtureMem osFail4 (-EAGAIN))) ∧
    ¬ execConnectRel sBlock (applySyscallResult sBlock (AsmCore.SyscallResult.retVal netFixtureMem osConnecting4 (-ECONNREFUSED))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨EINTR, by unfold IsSocketErrno; simp, rfl⟩)
  · exact Or.inr (Or.inr ⟨EAGAIN, by unfold IsSocketErrno; simp, rfl⟩)
  · exact Or.inr (Or.inr ⟨EINTR, by unfold IsSocketErrno; simp, rfl⟩)
  · exact Or.inr (Or.inr ⟨EAGAIN, by unfold IsSocketErrno; simp, rfl⟩)
  · exact Or.inr (Or.inr ⟨ECONNREFUSED, by unfold IsSocketErrno; simp, rfl⟩)
  · intro h
    rcases h with h0 | ⟨_, _, hinp⟩ | ⟨e, he, herr⟩
    · exact absurd (congrArg (fun st => st.readReg64 .x0) h0) (by decide)
    · exact absurd (congrArg (fun st => st.os.fs.fds 9#64) hinp) (by decide)
    · have hx0 := congrArg (fun st => st.readReg64 .x0) herr
      have hne : (-EINPROGRESS : BitVec 64) ≠ -e := by
        unfold IsSocketErrno at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact hne (by simpa [applySyscallResult, AsmCore.SyscallResult.retVal, CpuState.readReg64,
        CpuState.writeReg64, CpuState.advancePC, RegFile.read, RegFile.write] using hx0)
  · intro h
    rcases h with h0 | ⟨hnb, _, _⟩ | ⟨e, _, herr⟩
    · exact absurd (congrArg (fun st => st.readReg64 .x0) h0) (by decide)
    · exact absurd hnb (by decide)
    · have hx0 := congrArg (fun st => st.readReg64 .x0) herr
      have heq : (-EINTR : BitVec 64) = -e := by
        simpa [applySyscallResult, AsmCore.SyscallResult.retVal, CpuState.readReg64,
          CpuState.writeReg64, CpuState.advancePC, RegFile.read, RegFile.write] using hx0
      have he : e = EINTR := by bv_omega
      subst he
      exact absurd (congrArg (fun st => st.os.fs.fds 4#64) herr) (by decide)
  · intro h
    rcases h with h0 | ⟨hnb, _, _⟩ | ⟨e, _, herr⟩
    · exact absurd (congrArg (fun st => st.readReg64 .x0) h0) (by decide)
    · exact absurd hnb (by decide)
    · have hx0 := congrArg (fun st => st.readReg64 .x0) herr
      have heq : (-EAGAIN : BitVec 64) = -e := by
        simpa [applySyscallResult, AsmCore.SyscallResult.retVal, CpuState.readReg64,
          CpuState.writeReg64, CpuState.advancePC, RegFile.read, RegFile.write] using hx0
      have he : e = EAGAIN := by bv_omega
      subst he
      exact absurd (congrArg (fun st => st.os.fs.fds 4#64) herr) (by decide)
  · intro h
    rcases h with h0 | ⟨hnb, _, _⟩ | ⟨e, _, herr⟩
    · exact absurd (congrArg (fun st => st.readReg64 .x0) h0) (by decide)
    · exact absurd hnb (by decide)
    · have hx0 := congrArg (fun st => st.readReg64 .x0) herr
      have heq : (-ECONNREFUSED : BitVec 64) = -e := by
        simpa [applySyscallResult, AsmCore.SyscallResult.retVal, CpuState.readReg64,
          CpuState.writeReg64, CpuState.advancePC, RegFile.read, RegFile.write] using hx0
      have he : e = ECONNREFUSED := by bv_omega
      subst he
      exact absurd (congrArg (fun st => st.os.fs.fds 4#64) herr) (by decide)

def connectingFixtureOs : LinuxOsState :=
  let fs := fsWithStdio
    |>.setFd 4#64 (some (sockDescEntry (.inet .stream (.connecting samplePeer)) true))
    |>.setFd 6#64 (some (sockDescEntry (.inet .dgram (.connecting samplePeer))))
  { fs := fs }

def pollConnectingMem : Memory :=
  let ufdStream := leBytes32 4#32 ++ leBytes16 POLLIN ++ leBytes16 0#16
  let ufdDgram := leBytes32 6#32 ++ leBytes16 POLLIN ++ leBytes16 0#16
  memOfRegions
    [{ start := sampleBufPtr, perm := .rw, bytes := ufdStream ++ ufdDgram },
     { start := sampleAddrPtr, perm := .rw, bytes := leBytes64 0#64 ++ leBytes64 0#64 },
     { start := sampleOptPtr, perm := .rw, bytes := leBytes64 1#64 ++ leBytes64 0#64 }]

/-- Every subsequent socket operation (`connect`, `sendto`, `recvfrom`, `getsockopt`, `setsockopt`,
    `shutdown`, and `ppoll`) on an in-progress `.connecting peer` socket deterministically traps
    with `.Exception`. -/
theorem connecting_socket_ops_trap_ok :
    (∀ s', execConnectRel (mkState netFixtureMem connectingFixtureOs 4#64 sampleAddrPtr 16#64) s' →
      isExceptionStatus s'.status = true) ∧
    (∀ s', execConnectRel (mkState netFixtureMem connectingFixtureOs 6#64 sampleAddrPtr 16#64) s' →
      isExceptionStatus s'.status = true) ∧
    (∀ s', execSendtoRel (mkState netFixtureMem connectingFixtureOs 4#64 sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      isExceptionStatus s'.status = true) ∧
    (∀ s', execSendtoRel (mkState netFixtureMem connectingFixtureOs 6#64 sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      isExceptionStatus s'.status = true) ∧
    (∀ s', execSendtoRel (mkState netFixtureMem connectingFixtureOs 6#64 sampleBufPtr 4#64 0#64 sampleAddrPtr 16#64) s' →
      isExceptionStatus s'.status = true) ∧
    (∀ s', execRecvfromRel (mkState netFixtureMem connectingFixtureOs 4#64 sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      isExceptionStatus s'.status = true) ∧
    (∀ s', execRecvfromRel (mkState netFixtureMem connectingFixtureOs 6#64 sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      isExceptionStatus s'.status = true) ∧
    (∀ s', execGetsockoptRel (mkState netFixtureMem connectingFixtureOs 4#64 (SOL_SOCKET.zeroExtend 64) (SO_ERROR.zeroExtend 64) sampleOptPtr sampleLenPtr) s' →
      isExceptionStatus s'.status = true) ∧
    (∀ s', execGetsockoptRel (mkState netFixtureMem connectingFixtureOs 6#64 (SOL_SOCKET.zeroExtend 64) (SO_ERROR.zeroExtend 64) sampleOptPtr sampleLenPtr) s' →
      isExceptionStatus s'.status = true) ∧
    isExceptionStatus (execSetsockopt (mkState netFixtureMem connectingFixtureOs 4#64 (SOL_SOCKET.zeroExtend 64) (SO_BROADCAST.zeroExtend 64) sampleOptPtr 4#64)).status = true ∧
    isExceptionStatus (execSetsockopt (mkState netFixtureMem connectingFixtureOs 6#64 (SOL_SOCKET.zeroExtend 64) (SO_BROADCAST.zeroExtend 64) sampleOptPtr 4#64)).status = true ∧
    (∀ s', execShutdownRel (mkState netFixtureMem connectingFixtureOs 4#64 (SHUT_RDWR.zeroExtend 64)) s' →
      isExceptionStatus s'.status = true) ∧
    (∀ s', execShutdownRel (mkState netFixtureMem connectingFixtureOs 6#64 (SHUT_RDWR.zeroExtend 64)) s' →
      isExceptionStatus s'.status = true) ∧
    (∀ s', execPpollRel (mkState pollConnectingMem connectingFixtureOs sampleBufPtr 1#64 sampleAddrPtr 0#64 8#64) s' →
      isExceptionStatus s'.status = true) ∧
    (∀ s', execPpollRel (mkState pollConnectingMem connectingFixtureOs sampleBufPtr 1#64 sampleOptPtr 0#64 8#64) s' →
      isExceptionStatus s'.status = true) ∧
    (∀ s', execPpollRel (mkState pollConnectingMem connectingFixtureOs (sampleBufPtr + 8#64) 1#64 sampleAddrPtr 0#64 8#64) s' →
      isExceptionStatus s'.status = true) ∧
    (∀ s', execPpollRel (mkState pollConnectingMem connectingFixtureOs (sampleBufPtr + 8#64) 1#64 sampleOptPtr 0#64 8#64) s' →
      isExceptionStatus s'.status = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro s' h; change s' = _ at h; subst h; decide +kernel)

/-! ## Expanded `IsSocketErrno` & Relational Fault/Protocol Error Ordering -/

/-- All 7 newly added socket errnos have the Linux generic UAPI numbers and satisfy
    `IsSocketErrno`. -/
theorem isSocketErrno_new_errnos_ok :
    ENONET = 64#64 ∧ EPROTO = 71#64 ∧ ENOPROTOOPT = 92#64 ∧ EOPNOTSUPP = 95#64 ∧
    ENETDOWN = 100#64 ∧ ECONNABORTED = 103#64 ∧ EHOSTDOWN = 112#64 ∧
    IsSocketErrno ENOPROTOOPT ∧ IsSocketErrno EHOSTDOWN ∧ IsSocketErrno ENONET ∧
    IsSocketErrno EOPNOTSUPP ∧ IsSocketErrno EPROTO ∧ IsSocketErrno ECONNABORTED ∧
    IsSocketErrno ENETDOWN := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold IsSocketErrno; simp)

/-- `recvfrom` on `.unix .stream` accepts `-EINVAL` (Linux returns `-EINVAL` for unconnected
    `AF_UNIX` stream sockets), while connected `.inet .stream` with `srcAddr = 0` rejects `-EINVAL`. -/
theorem recvfrom_unix_stream_einval_ok :
    let sUnix := mkState netFixtureMem netFixtureOs 8#64 sampleBufPtr 4#64 0#64 0#64 0#64
    let sInet := mkState netFixtureMem netFixtureOs 5#64 sampleBufPtr 4#64 0#64 0#64 0#64
    execRecvfromRel sUnix (applySyscallResult sUnix (AsmCore.SyscallResult.retVal netFixtureMem netFixtureOs (-EINVAL))) ∧
    ¬ execRecvfromRel sInet (applySyscallResult sInet (AsmCore.SyscallResult.retVal netFixtureMem netFixtureOs (-EINVAL))) := by
  dsimp only
  constructor
  · exact Or.inr ⟨EINVAL, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), rfl⟩
  · intro h
    rcases h with ⟨origLen, _, ⟨hle, _⟩, heq⟩ | ⟨e, he, herr⟩
    · have hx0 := congrArg (fun st => st.readReg64 .x0) heq
      have hval : (-EINVAL : BitVec 64) = BitVec.ofNat 64 origLen := by
        simpa [applySyscallResult, AsmCore.SyscallResult.retVal, CpuState.readReg64,
          CpuState.writeReg64, CpuState.advancePC, RegFile.read, RegFile.write] using hx0
      have hle4 : origLen ≤ 4 := Nat.le_trans hle (by decide)
      have hnat := congrArg BitVec.toNat hval
      simp only [EINVAL, BitVec.toNat_neg, BitVec.toNat_ofNat] at hnat
      omega
    · have hx0 := congrArg (fun st => st.readReg64 .x0) herr
      have hval : (-EINVAL : BitVec 64) = -e := by
        simpa [applySyscallResult, AsmCore.SyscallResult.retVal, CpuState.readReg64,
          CpuState.writeReg64, CpuState.advancePC, RegFile.read, RegFile.write] using hx0
      have heq : e = EINVAL := by bv_omega
      subst heq
      rcases he with hs | hnc | ⟨hnone, _, _⟩
      · unfold IsSocketErrno at hs
        rcases hs with h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h <;> exact absurd h (by decide)
      · exact absurd hnc (by decide)
      · exact absurd hnone (by decide)

/-- Relational `EFAULT` vs protocol error in `sendto` with an unreadable `buf` (within `vaLim`):
    accepts `-EFAULT`, `-EAGAIN`, and `SIGPIPE` (`.Signaled 13#7` on stream), while rejecting a
    positive byte-count return. -/
theorem sendto_unreadable_buf_relational_ok :
    let sIn := mkState Mem.empty netFixtureOs 5#64 sampleBufPtr 4#64 0#64 0#64 0#64
    execSendtoRel sIn (applySyscallResult sIn (AsmCore.SyscallResult.retVal Mem.empty netFixtureOs (-EFAULT))) ∧
    execSendtoRel sIn (applySyscallResult sIn (AsmCore.SyscallResult.retVal Mem.empty netFixtureOs (-EAGAIN))) ∧
    execSendtoRel sIn (applySyscallResult sIn (AsmCore.SyscallResult.halt Mem.empty netFixtureOs (.Signaled 13#7))) ∧
    ¬ execSendtoRel sIn (applySyscallResult sIn (AsmCore.SyscallResult.retVal Mem.empty netFixtureOs 4#64)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨EAGAIN, Or.inl (by unfold IsSocketErrno; simp), rfl⟩
  · exact Or.inr ⟨EPIPE, Or.inl (by unfold IsSocketErrno; simp), rfl⟩
  · intro h
    rcases h with hef | ⟨e, he, herr⟩
    · exact absurd (congrArg (fun st => st.readReg64 .x0) hef) (by decide)
    · by_cases hpipe : e = EPIPE
      · subst hpipe
        exact absurd (congrArg (fun st => st.status) herr) (by decide)
      · have hbeq : (e == EPIPE) = false := beq_eq_false_iff_ne.mpr hpipe
        simp only [hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at herr
        have hx0 := congrArg (fun st => st.readReg64 .x0) herr
        have hval : (4#64 : BitVec 64) = -e := by
          simpa [applySyscallResult, AsmCore.SyscallResult.retVal, CpuState.readReg64,
            CpuState.writeReg64, CpuState.advancePC, RegFile.read, RegFile.write] using hx0
        rcases he with hs | rfl | rfl
        · unfold IsSocketErrno at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hval (by decide)
        · exact absurd hval (by decide)
        · exact absurd hval (by decide)

/-- Relational `EFAULT` vs protocol error vs 0-byte EOF in `recvfrom` with an unwritable `buf`
    (within `vaLim`): accepts `-EFAULT`, `-EAGAIN`, and `0#64`, while rejecting positive byte
    counts. -/
theorem recvfrom_unwritable_buf_relational_ok :
    let sIn := mkState Mem.empty netFixtureOs 5#64 sampleBufPtr 4#64 0#64 0#64 0#64
    execRecvfromRel sIn (applySyscallResult sIn (AsmCore.SyscallResult.retVal Mem.empty netFixtureOs (-EFAULT))) ∧
    execRecvfromRel sIn (applySyscallResult sIn (AsmCore.SyscallResult.retVal Mem.empty netFixtureOs (-EAGAIN))) ∧
    execRecvfromRel sIn (applySyscallResult sIn (AsmCore.SyscallResult.retVal Mem.empty netFixtureOs 0#64)) ∧
    ¬ execRecvfromRel sIn (applySyscallResult sIn (AsmCore.SyscallResult.retVal Mem.empty netFixtureOs 1#64)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨EAGAIN, Or.inl (by unfold IsSocketErrno; simp), rfl⟩)
  · exact Or.inr (Or.inr rfl)
  · intro h
    rcases h with hef | ⟨e, he, herr⟩ | heof
    · exact absurd (congrArg (fun st => st.readReg64 .x0) hef) (by decide)
    · have hx0 := congrArg (fun st => st.readReg64 .x0) herr
      have hval : (1#64 : BitVec 64) = -e := by
        simpa [applySyscallResult, AsmCore.SyscallResult.retVal, CpuState.readReg64,
          CpuState.writeReg64, CpuState.advancePC, RegFile.read, RegFile.write] using hx0
      rcases he with hs | rfl | ⟨hnone, _, _⟩
      · unfold IsSocketErrno at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hval (by decide)
      · exact absurd hval (by decide)
      · exact absurd hnone (by decide)
    · exact absurd (congrArg (fun st => st.readReg64 .x0) heof) (by decide)

/-- Relational `EFAULT`/`EINVAL` vs protocol error in `recvfrom` with bad `addrlenPtr` or negative
    `*addrlenPtr` on a writable `buf`: accepts `-EFAULT`/`-EINVAL` with either `0` or non-empty
    received bytes written to `buf`, as well as a protocol error (`-EAGAIN`) with `mem` unchanged. -/
theorem recvfrom_bad_srcaddr_relational_ok :
    let sBadPtr := mkState netFixtureMem netFixtureOs 7#64 sampleBufPtr 4#64 0#64 sampleAddrPtr 0x50000#64
    let memNegLen := memOfRegions
      [{ start := sampleBufPtr, perm := .rw, bytes := [0#8, 0#8, 0#8, 0#8] },
       { start := sampleLenPtr, perm := .rw, bytes := leBytes32 (-1#32) }]
    let sNegLen := mkState memNegLen netFixtureOs 7#64 sampleBufPtr 4#64 0#64 sampleAddrPtr sampleLenPtr
    execRecvfromRel sBadPtr (applySyscallResult sBadPtr
      (AsmCore.SyscallResult.retVal (netFixtureMem.writeBytes sampleBufPtr []) netFixtureOs (-EFAULT))) ∧
    execRecvfromRel sBadPtr (applySyscallResult sBadPtr
      (AsmCore.SyscallResult.retVal (netFixtureMem.writeBytes sampleBufPtr [0xde#8, 0xad#8]) netFixtureOs (-EFAULT))) ∧
    execRecvfromRel sBadPtr (applySyscallResult sBadPtr
      (AsmCore.SyscallResult.retVal netFixtureMem netFixtureOs (-EAGAIN))) ∧
    execRecvfromRel sNegLen (applySyscallResult sNegLen
      (AsmCore.SyscallResult.retVal (memNegLen.writeBytes sampleBufPtr []) netFixtureOs (-EINVAL))) ∧
    execRecvfromRel sNegLen (applySyscallResult sNegLen
      (AsmCore.SyscallResult.retVal (memNegLen.writeBytes sampleBufPtr [0xaa#8, 0xbb#8, 0xcc#8]) netFixtureOs (-EINVAL))) ∧
    execRecvfromRel sNegLen (applySyscallResult sNegLen
      (AsmCore.SyscallResult.retVal memNegLen netFixtureOs (-EAGAIN))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Or.inl ⟨[], by decide, rfl⟩
  · exact Or.inl ⟨[0xde#8, 0xad#8], by decide, rfl⟩
  · exact Or.inr ⟨EAGAIN, Or.inl (by unfold IsSocketErrno; simp), rfl⟩
  · exact Or.inl ⟨[], by decide, rfl⟩
  · exact Or.inl ⟨[0xaa#8, 0xbb#8, 0xcc#8], by decide, rfl⟩
  · exact Or.inr ⟨EAGAIN, Or.inl (by unfold IsSocketErrno; simp), rfl⟩

/-! ## `ppoll` Remaining-Timeout (`*tsp`) Writeback -/

def tspRwPosMem : Memory :=
  memOfRegions [{ start := sampleAddrPtr, perm := .rw, bytes := leBytes64 5#64 ++ leBytes64 500#64 }]

def tspRoPosMem : Memory :=
  memOfRegions [{ start := sampleAddrPtr, perm := .ro, bytes := leBytes64 5#64 ++ leBytes64 500#64 }]

def tspRwZeroMem : Memory :=
  memOfRegions [{ start := sampleAddrPtr, perm := .rw, bytes := leBytes64 0#64 ++ leBytes64 0#64 }]

private theorem read8_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  unfold Mem.read8 Mem.write8
  by_cases h : b = a <;> simp [h]

private theorem read8_writeBytes_outside (m : Memory) (base a : BitVec 64) (bs : List (BitVec 8))
    (h : ∀ i < bs.length, a ≠ base + BitVec.ofNat 64 i) :
    (m.writeBytes base bs).read8 a = m.read8 a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    simp only [Mem.writeBytes]
    rw [ih _ (base + 1#64)]
    · rw [read8_write8]
      have h0 : a ≠ base := by simpa using h 0 (Nat.zero_lt_succ _)
      simp [h0]
    · intro j hj
      have h1 := h (j + 1) (Nat.succ_lt_succ hj)
      have haddr : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by
        rw [BitVec.add_assoc]
        congr 1
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]
      rw [haddr]
      exact h1

private theorem read8_writeBytes_nth (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length < 2 ^ 64) (i : Nat) (hi : i < bs.length) :
    (m.writeBytes base bs).read8 (base + BitVec.ofNat 64 i) = bs[i] := by
  induction bs generalizing m base i with
  | nil => cases hi
  | cons b rest ih =>
    simp only [Mem.writeBytes]
    cases i with
    | zero =>
      rw [read8_writeBytes_outside]
      · simp [read8_write8]
      · intro j hj heq
        have hsub : BitVec.ofNat 64 0 = BitVec.ofNat 64 (j + 1) := by
          have h2 : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by
            rw [BitVec.add_assoc]
            congr 1
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]
          rw [h2] at heq
          bv_omega
        have hnat := congrArg BitVec.toNat hsub
        simp only [BitVec.toNat_ofNat] at hnat
        simp only [List.length_cons] at hlen
        omega
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have haddr : base + BitVec.ofNat 64 (k + 1) = (base + 1#64) + BitVec.ofNat 64 k := by
        rw [BitVec.add_assoc]
        congr 1
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]
      rw [haddr]
      exact ih (m.write8 base b) (base + 1#64) (by simp only [List.length_cons] at hlen; omega) k hk

private theorem eq_of_leBytes64_eq {x y : BitVec 64} (h : leBytes64 x = leBytes64 y) : x = y := by
  unfold leBytes64 at h
  simp only [List.cons.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have get_byte : ∀ (i : Nat), i < 8 →
      (x.extractLsb' (i * 8) 8 = y.extractLsb' (i * 8) 8) →
      ∀ (j : Nat), j < 8 → x.getLsbD (i * 8 + j) = y.getLsbD (i * 8 + j) := by
    intro i _ hbyte j hj
    have := congrArg (fun b => b.getLsbD j) hbyte
    simpa [BitVec.getLsbD_extractLsb', hj] using this
  have hq : k / 8 < 8 := by omega
  have hr : k % 8 < 8 := by omega
  have hk_eq : k / 8 * 8 + k % 8 = k := by omega
  rw [← hk_eq]
  rcases (show k / 8 = 0 ∨ k / 8 = 1 ∨ k / 8 = 2 ∨ k / 8 = 3 ∨
      k / 8 = 4 ∨ k / 8 = 5 ∨ k / 8 = 6 ∨ k / 8 = 7 by omega) with
    hd | hd | hd | hd | hd | hd | hd | hd <;> rw [hd]
  · exact get_byte 0 (by omega) h0 _ hr
  · exact get_byte 1 (by omega) h1 _ hr
  · exact get_byte 2 (by omega) h2 _ hr
  · exact get_byte 3 (by omega) h3 _ hr
  · exact get_byte 4 (by omega) h4 _ hr
  · exact get_byte 5 (by omega) h5 _ hr
  · exact get_byte 6 (by omega) h6 _ hr
  · exact get_byte 7 (by omega) h7 _ hr

private theorem wrTsp_inj {m : Memory} {a1 b1 a2 b2 : BitVec 64}
    (h : m.writeBytes sampleAddrPtr (leBytes64 a1 ++ leBytes64 b1) =
         m.writeBytes sampleAddrPtr (leBytes64 a2 ++ leBytes64 b2)) :
    a1 = a2 ∧ b1 = b2 := by
  have hbyte : ∀ i (hi : i < 16),
      (leBytes64 a1 ++ leBytes64 b1)[i]'(by simp [leBytes64]; omega) =
      (leBytes64 a2 ++ leBytes64 b2)[i]'(by simp [leBytes64]; omega) := by
    intro i hi
    have h1 := read8_writeBytes_nth m sampleAddrPtr (leBytes64 a1 ++ leBytes64 b1) (by simp [leBytes64]) i (by simp [leBytes64]; omega)
    have h2 := read8_writeBytes_nth m sampleAddrPtr (leBytes64 a2 ++ leBytes64 b2) (by simp [leBytes64]) i (by simp [leBytes64]; omega)
    rw [← h1, h, h2]
  have hlist : leBytes64 a1 ++ leBytes64 b1 = leBytes64 a2 ++ leBytes64 b2 := by
    apply List.ext_getElem (by simp [leBytes64])
    intro i h1 h2
    exact hbyte i (by simp [leBytes64] at h1; omega)
  have hsplit := List.append_inj hlist (by simp [leBytes64])
  exact ⟨eq_of_leBytes64_eq hsplit.1, eq_of_leBytes64_eq hsplit.2⟩

/-- Positive-timeout `ppoll` with writable `*tsp` accepts valid remaining-timeout writeback
    `(0, 0)` and `(tvSec, tvNsec)` and rejects invalid writeback (`remSec > tvSec`,
    `remNsec ≥ 10^9`, or `remSec = tvSec ∧ remNsec > tvNsec`); read-only `*tsp` leaves memory
    unchanged; zero timeout rejects `*tsp` mutation. -/
theorem ppoll_tsp_writeback_ok :
    let sPosRw := mkState tspRwPosMem netFixtureOs 0#64 0#64 sampleAddrPtr 0#64 8#64
    let sPosRo := mkState tspRoPosMem netFixtureOs 0#64 0#64 sampleAddrPtr 0#64 8#64
    let sZeroRw := mkState tspRwZeroMem netFixtureOs 0#64 0#64 sampleAddrPtr 0#64 8#64
    let wrTsp (m : Memory) (sec nsec : BitVec 64) : Memory :=
      m.writeBytes sampleAddrPtr (leBytes64 sec ++ leBytes64 nsec)
    execPpollRel sPosRw (applySyscallResult sPosRw
      (AsmCore.SyscallResult.retVal (wrTsp tspRwPosMem 0#64 0#64) netFixtureOs 0#64)) ∧
    execPpollRel sPosRw (applySyscallResult sPosRw
      (AsmCore.SyscallResult.retVal (wrTsp tspRwPosMem 5#64 500#64) netFixtureOs (-EINTR))) ∧
    ¬ execPpollRel sPosRw (applySyscallResult sPosRw
      (AsmCore.SyscallResult.retVal (wrTsp tspRwPosMem 6#64 0#64) netFixtureOs 0#64)) ∧
    ¬ execPpollRel sPosRw (applySyscallResult sPosRw
      (AsmCore.SyscallResult.retVal (wrTsp tspRwPosMem 0#64 1000000000#64) netFixtureOs 0#64)) ∧
    ¬ execPpollRel sPosRw (applySyscallResult sPosRw
      (AsmCore.SyscallResult.retVal (wrTsp tspRwPosMem 5#64 501#64) netFixtureOs 0#64)) ∧
    execPpollRel sPosRo (applySyscallResult sPosRo
      (AsmCore.SyscallResult.retVal tspRoPosMem netFixtureOs 0#64)) ∧
    execPpollRel sPosRo (applySyscallResult sPosRo
      (AsmCore.SyscallResult.retVal tspRoPosMem netFixtureOs (-EINTR))) ∧
    ¬ execPpollRel sPosRo (applySyscallResult sPosRo
      (AsmCore.SyscallResult.retVal (wrTsp tspRoPosMem 0#64 0#64) netFixtureOs 0#64)) ∧
    execPpollRel sZeroRw (applySyscallResult sZeroRw
      (AsmCore.SyscallResult.retVal tspRwZeroMem netFixtureOs 0#64)) ∧
    ¬ execPpollRel sZeroRw (applySyscallResult sZeroRw
      (AsmCore.SyscallResult.retVal (wrTsp tspRwZeroMem 1#64 0#64) netFixtureOs 0#64)) := by
  dsimp only
  have hPosRwElim : ∀ s', execPpollRel (mkState tspRwPosMem netFixtureOs 0#64 0#64 sampleAddrPtr 0#64 8#64) s' ↔
      (∃ remSec remNsec : BitVec 64,
        (!remSec.slt 0#64) = true ∧ (!remNsec.slt 0#64) = true ∧
        remNsec.toNat < NSEC_PER_SEC ∧
        (remSec.slt 5#64 = true ∨ (remSec = 5#64 ∧ !(500#64).slt remNsec = true)) ∧
        s' = applySyscallResult (mkState tspRwPosMem netFixtureOs 0#64 0#64 sampleAddrPtr 0#64 8#64)
          (AsmCore.SyscallResult.retVal
            (tspRwPosMem.writeBytes sampleAddrPtr (leBytes64 remSec ++ leBytes64 remNsec)) netFixtureOs 0#64)) ∨
      (∃ remSec remNsec : BitVec 64,
        (!remSec.slt 0#64) = true ∧ (!remNsec.slt 0#64) = true ∧
        remNsec.toNat < NSEC_PER_SEC ∧
        (remSec.slt 5#64 = true ∨ (remSec = 5#64 ∧ !(500#64).slt remNsec = true)) ∧
        s' = applySyscallResult (mkState tspRwPosMem netFixtureOs 0#64 0#64 sampleAddrPtr 0#64 8#64)
          (AsmCore.SyscallResult.retVal
            (tspRwPosMem.writeBytes sampleAddrPtr (leBytes64 remSec ++ leBytes64 remNsec)) netFixtureOs (-EINTR))) := by
    intro s'
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hPosRwElim _).mpr (Or.inl ⟨0#64, 0#64, by decide, by decide, by decide, Or.inl (by decide), rfl⟩)
  · exact (hPosRwElim _).mpr (Or.inr ⟨5#64, 500#64, by decide, by decide, by decide, Or.inr ⟨rfl, by decide⟩, rfl⟩)
  · intro h
    rcases (hPosRwElim _).mp h with ⟨remSec, remNsec, _, _, _, hle, heq⟩ | ⟨_, _, _, _, _, _, heq⟩
    · have hmem := congrArg (fun st => st.mem) heq
      have ⟨hs, _⟩ := wrTsp_inj hmem
      subst hs
      rcases hle with hlt | ⟨heq5, _⟩
      · exact absurd hlt (by decide)
      · exact absurd heq5 (by decide)
    · have hx0 := congrArg (fun st => st.readReg64 .x0) heq
      simp only [AsmCore.SyscallResult.retVal, CpuState.readReg64, RegFile.read, RegFile.write] at hx0
      exact absurd hx0 (by decide)
  · intro h
    rcases (hPosRwElim _).mp h with ⟨remSec, remNsec, _, _, hnsec, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩
    · have hmem := congrArg (fun st => st.mem) heq
      have ⟨_, hn⟩ := wrTsp_inj hmem
      subst hn
      exact absurd hnsec (by decide)
    · have hx0 := congrArg (fun st => st.readReg64 .x0) heq
      simp only [AsmCore.SyscallResult.retVal, CpuState.readReg64, RegFile.read, RegFile.write] at hx0
      exact absurd hx0 (by decide)
  · intro h
    rcases (hPosRwElim _).mp h with ⟨remSec, remNsec, _, _, _, hle, heq⟩ | ⟨_, _, _, _, _, _, heq⟩
    · have hmem := congrArg (fun st => st.mem) heq
      have ⟨hs, hn⟩ := wrTsp_inj hmem
      subst hs; subst hn
      rcases hle with hlt | ⟨_, hnle⟩
      · exact absurd hlt (by decide)
      · exact absurd hnle (by decide)
    · have hx0 := congrArg (fun st => st.readReg64 .x0) heq
      simp only [AsmCore.SyscallResult.retVal, CpuState.readReg64, RegFile.read, RegFile.write] at hx0
      exact absurd hx0 (by decide)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · intro h
    rcases h with h0 | he
    · exact absurd (congrArg (fun st => st.mem.read8 sampleAddrPtr) h0) (by decide)
    · exact absurd (congrArg (fun st => st.readReg64 .x0) he) (by decide)
  · exact rfl
  · intro h
    exact absurd (congrArg (fun st => st.mem.read8 sampleAddrPtr) h) (by decide)

/-- Net-#1: `shutdown(unconnected_tcp, SHUT_RD)` sets `sockRcvShutdown = true` while returning
    `-ENOTCONN`, and a subsequent `recvfrom` on that socket returns `0` (`RCV_SHUTDOWN` checked
    before `TCP_CLOSE` in `tcp_recvmsg_locked`). -/
theorem shutdown_unconnected_tcp_sets_rcv_shutdown_and_recvfrom_eof :
    let sShut := mkState netFixtureMem netFixtureOs 4#64 (SHUT_RD.zeroExtend 64)
    let osShut := netFixtureOs.setFs (netFixtureOs.fs.setFd 4#64
      (some { sockDescEntry (.inet .stream .unconnected) with sockRcvShutdown := true }))
    (∀ s', execShutdownRel sShut s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = -ENOTCONN ∧
      (s'.os.fs.fds 4#64).map (·.sockRcvShutdown) = some true) ∧
    (∀ s', execRecvfromRel (mkState netFixtureMem osShut 4#64 sampleBufPtr 4#64 0#64 0#64 0#64) s' →
      s'.status = .Running ∧ s'.readReg64 .x0 = 0#64) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro s' h; change s' = _ at h; subst h; decide +kernel
  · intro s' h; change s' = _ at h; subst h; decide +kernel

/-- Net-#2: `recvfrom` on a connected UDP socket with writable `*addrlenPtr` (`= 32`) and unmapped
    `srcAddr` writes `klen = 16` into `*addrlenPtr` before returning `-EFAULT`, matching Linux
    `move_addr_to_user`. -/
theorem recvfrom_fault_srcaddr_updates_addrlen :
    let unmappedSrc : BitVec 64 := 0x50000#64
    let mem0 := memOfRegions
      [{ start := sampleBufPtr, perm := .rw, bytes := [0#8, 0#8, 0#8, 0#8] },
       { start := sampleLenPtr, perm := .rw, bytes := leBytes32 32#32 }]
    let sIn := mkState mem0 netFixtureOs 7#64 sampleBufPtr 4#64 0#64 unmappedSrc sampleLenPtr
    let mLen := mem0.writeBytes sampleLenPtr (leBytes32 16#32)
    execRecvfromRel sIn (applySyscallResult sIn
      (AsmCore.SyscallResult.retVal (mLen.writeBytes sampleBufPtr []) netFixtureOs (-EFAULT))) ∧
    (mLen.writeBytes sampleBufPtr []).read32 sampleLenPtr = 16#32 := by
  dsimp only
  refine ⟨Or.inl ⟨[], by decide, rfl⟩, by decide +kernel⟩

/-- D3.A: On `.inet .stream (.connectFailed _)` with `sockErrCleared = false`, the first `recvfrom`
    permits both an `IsSocketErrno` error (e.g. `-ECONNREFUSED`) and `-ENOTCONN` while setting
    `sockErrCleared := true` (rejecting post-states that leave `sockErrCleared = false`). A
    subsequent `recvfrom` once `sockErrCleared = true` permits `-ENOTCONN` (or `0` when
    `sockRcvShutdown = true`) and rejects `-ECONNREFUSED`. -/
theorem recvfrom_connect_failed_err_consumed_once_ok :
    let descFailed := sockDescEntry (.inet .stream (.connectFailed samplePeer))
    let osCleared := netFixtureOs.setFs (netFixtureOs.fs.setFd 10#64
      (some { descFailed with sockErrCleared := true }))
    let osClearedShut := netFixtureOs.setFs (netFixtureOs.fs.setFd 10#64
      (some { descFailed with sockErrCleared := true, sockRcvShutdown := true }))
    let s1 := mkState netFixtureMem netFixtureOs 10#64 sampleBufPtr 4#64 0#64 0#64 0#64
    let s2 := mkState netFixtureMem osCleared 10#64 sampleBufPtr 4#64 0#64 0#64 0#64
    let s3 := mkState netFixtureMem osClearedShut 10#64 sampleBufPtr 4#64 0#64 0#64 0#64
    execRecvfromRel s1 (applySyscallResult s1 (AsmCore.SyscallResult.retVal netFixtureMem osCleared (-ECONNREFUSED))) ∧
    execRecvfromRel s1 (applySyscallResult s1 (AsmCore.SyscallResult.retVal netFixtureMem osCleared (-ENOTCONN))) ∧
    ¬ execRecvfromRel s1 (applySyscallResult s1 (AsmCore.SyscallResult.retVal netFixtureMem netFixtureOs (-ENOTCONN))) ∧
    (∀ s', execRecvfromRel s1 s' →
      s'.status = .Running ∧
      (s'.os.fs.fds 10#64).map (·.sockErrCleared) = some true ∧
      ((∃ e, IsSocketErrno e ∧ s'.readReg64 .x0 = -e) ∨ s'.readReg64 .x0 = -ENOTCONN)) ∧
    execRecvfromRel s2 (applySyscallResult s2 (AsmCore.SyscallResult.retVal netFixtureMem osCleared (-ENOTCONN))) ∧
    ¬ execRecvfromRel s2 (applySyscallResult s2 (AsmCore.SyscallResult.retVal netFixtureMem osCleared (-ECONNREFUSED))) ∧
    execRecvfromRel s3 (applySyscallResult s3 (AsmCore.SyscallResult.retVal netFixtureMem osClearedShut 0#64)) ∧
    ¬ execRecvfromRel s3 (applySyscallResult s3 (AsmCore.SyscallResult.retVal netFixtureMem osClearedShut (-ECONNREFUSED))) ∧
    ¬ execRecvfromRel s3 (applySyscallResult s3 (AsmCore.SyscallResult.retVal netFixtureMem osClearedShut (-ENOTCONN))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Or.inl ⟨ECONNREFUSED, by unfold IsSocketErrno; simp, rfl⟩
  · exact Or.inr rfl
  · intro h
    rcases h with ⟨_, _, heq⟩ | heq
    · have hclr := congrArg (fun st => (st.os.fs.fds 10#64).map (·.sockErrCleared)) heq
      simp only [AsmCore.SyscallResult.retVal] at hclr
      exact absurd hclr (by decide +kernel)
    · exact absurd (congrArg (fun st => (st.os.fs.fds 10#64).map (·.sockErrCleared)) heq) (by decide +kernel)
  · intro s' h
    rcases h with ⟨e, he, hEq⟩ | hEq
    · subst hEq
      exact ⟨rfl,
        by simp only [AsmCore.SyscallResult.retVal]; decide +kernel,
        Or.inl ⟨e, he, by simp [AsmCore.SyscallResult.retVal, CpuState.readReg64, RegFile.read, RegFile.write]⟩⟩
    · subst hEq
      exact ⟨rfl, by decide +kernel, Or.inr (by decide +kernel)⟩
  · exact rfl
  · intro h
    exact absurd (congrArg (fun st => st.readReg64 .x0) h) (by decide +kernel)
  · exact rfl
  · intro h
    exact absurd (congrArg (fun st => st.readReg64 .x0) h) (by decide +kernel)
  · intro h
    exact absurd (congrArg (fun st => st.readReg64 .x0) h) (by decide +kernel)

end Arm64.Testing.Regression.NetSyscalls
