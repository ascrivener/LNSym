/* Differential-testing entry point for sail-arm (replaces src/elfmain.sail).
   Test vectors are loaded raw at TESTS with `-b 0x90000000,tests.bin`:
     word 0: number of tests N
     each test (35 words, little-endian 64-bit):
       opcode, X0..X30, NZCV (bits 3..0 = N Z C V), MEM0, MEM1
   For each test: reset, write X0..X30 and NZCV, put MEM0/MEM1 at SCRATCH, put the opcode
   at CODE, set PC = CODE, step once, then print PC, NZCV, X0..X30 and the two scratch words. */

let COLD_RESET : bool = true

val get_cycle_count = { c: "get_cycle_count" } : unit -> int
val check_cycle_count = { c: "cycle_count" } : unit -> unit
val __GetVerbosity = {c: "sail_get_verbosity"}: unit -> bits(64)

let TESTS   : bits(64) = 0x0000000090000000
let CODE    : bits(64) = 0x0000000000001000
let SCRATCH : bits(64) = 0x0000000080000000

/* The C runtime's emulator memory, as used by sail-arm's own memory accesses. */
val h_read_mem = impure "emulator_read_mem" : forall 'n 'addrsize, 'n >= 0 & 'addrsize in {32, 64}.
    (int('addrsize), bits('addrsize), int('n)) -> bits(8 * 'n)
val h_write_mem = impure "emulator_write_mem" : forall 'n 'addrsize, 'n > 0 & 'addrsize in {32, 64}.
    (int('addrsize), bits('addrsize), int('n), bits(8 * 'n)) -> bool

val rd64 : bits(64) -> bits(64)
function rd64(a) = h_read_mem(64, a, 8)

val wr64 : (bits(64), bits(64)) -> unit
function wr64(a, v) = { let _ = h_write_mem(64, a, 8, v); () }

val main : unit -> unit

function main() = {
  let n = UInt(rd64(TESTS));
  foreach (i from 0 to (n - 1)) {
    let base = TESTS + get_slice_int(64, 8 + i * 35 * 8, 0);
    __InitSystem();
    let opcode = rd64(base);
    foreach (r from 0 to 30) {
      X_set(r, 64) = rd64(base + get_slice_int(64, 8 * (r + 1), 0))
    };
    let nzcv = rd64(base + get_slice_int(64, 8 * 32, 0));
    PSTATE.N = [nzcv[3]];
    PSTATE.Z = [nzcv[2]];
    PSTATE.C = [nzcv[1]];
    PSTATE.V = [nzcv[0]];
    wr64(SCRATCH, rd64(base + get_slice_int(64, 8 * 33, 0)));
    wr64(SCRATCH + 0x0000000000000008, rd64(base + get_slice_int(64, 8 * 34, 0)));
    let _ = h_write_mem(64, CODE, 4, opcode[31 .. 0]);
    _PC = CODE;
    SEE = -1;
    __TopLevel();
    __CycleEnd();
    out : string = concat_str("T ", concat_str(DecStr(i), concat_str(" PC=", HexStr(UInt(_PC)))));
    out = concat_str(out, concat_str(" NZCV=", HexStr(UInt(PSTATE.N @ PSTATE.Z @ PSTATE.C @ PSTATE.V))));
    foreach (r from 0 to 30) {
      out = concat_str(out, concat_str(" X", concat_str(DecStr(r), concat_str("=", HexStr(UInt(X_read(r, 64)))))))
    };
    out = concat_str(out, concat_str(" M0=", HexStr(UInt(rd64(SCRATCH)))));
    out = concat_str(out, concat_str(" M1=", HexStr(UInt(rd64(SCRATCH + 0x0000000000000008)))));
    print_endline(out)
  }
}
