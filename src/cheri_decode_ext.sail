/*=======================================================================================*/
/*  CHERI RISCV Sail Model                                                               */
/*                                                                                       */
/*  This CHERI Sail RISC-V architecture model here, comprising all files and             */
/*  directories except for the snapshots of the Lem and Sail libraries in the            */
/*  prover_snapshots directory (which include copies of their licenses), is subject      */
/*  to the BSD two-clause licence below.                                                 */
/*                                                                                       */
/*  Copyright (c) 2017-2021                                                              */
/*    Alasdair Armstrong                                                                 */
/*    Thomas Bauereiss                                                                   */
/*    Brian Campbell                                                                     */
/*    Jessica Clarke                                                                     */
/*    Nathaniel Wesley Filardo (contributions prior to July 2020, thereafter Microsoft)  */
/*    Alexandre Joannou                                                                  */
/*    Microsoft                                                                          */
/*    Prashanth Mundkur                                                                  */
/*    Robert Norton-Wright (contributions prior to March 2020, thereafter Microsoft)     */
/*    Alexander Richardson                                                               */
/*    Peter Rugg                                                                         */
/*    Peter Sewell                                                                       */
/*                                                                                       */
/*  All rights reserved.                                                                 */
/*                                                                                       */
/*  This software was developed by SRI International and the University of               */
/*  Cambridge Computer Laboratory (Department of Computer Science and                    */
/*  Technology) under DARPA/AFRL contract FA8650-18-C-7809 ("CIFV"), and                 */
/*  under DARPA contract HR0011-18-C-0016 ("ECATS") as part of the DARPA                 */
/*  SSITH research programme.                                                            */
/*                                                                                       */
/*  This software was developed within the Rigorous Engineering of                       */
/*  Mainstream Systems (REMS) project, partly funded by EPSRC grant                      */
/*  EP/K008528/1, at the Universities of Cambridge and Edinburgh.                        */
/*                                                                                       */
/*  This project has received funding from the European Research Council                 */
/*  (ERC) under the European Union’s Horizon 2020 research and innovation                */
/*  programme (grant agreement 789108, ELVER).                                           */
/*                                                                                       */
/*  Redistribution and use in source and binary forms, with or without                   */
/*  modification, are permitted provided that the following conditions                   */
/*  are met:                                                                             */
/*  1. Redistributions of source code must retain the above copyright                    */
/*     notice, this list of conditions and the following disclaimer.                     */
/*  2. Redistributions in binary form must reproduce the above copyright                 */
/*     notice, this list of conditions and the following disclaimer in                   */
/*     the documentation and/or other materials provided with the                        */
/*     distribution.                                                                     */
/*                                                                                       */
/*  THIS SOFTWARE IS PROVIDED BY THE AUTHOR AND CONTRIBUTORS ``AS IS''                   */
/*  AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED                    */
/*  TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A                      */
/*  PARTICULAR PURPOSE ARE DISCLAIMED.  IN NO EVENT SHALL THE AUTHOR OR                  */
/*  CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,                         */
/*  SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT                     */
/*  LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF                     */
/*  USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND                  */
/*  ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,                   */
/*  OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT                   */
/*  OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF                   */
/*  SUCH DAMAGE.                                                                         */
/*=======================================================================================*/

/* kudu-fv: RV32E register check at decode.  CHERIoT has a 16-entry register
 * file, so an instruction that reads or writes x16-x31 is an illegal
 * instruction, which must take priority over every execute-time check (as in
 * Kudu, cheriot-ibex and lowRISC's encdec_r).  Upstream raises
 * Error_not_rv32e_register only when rX/wX/rC/wC touch the register, so a CSR
 * write, a CHERI fault or an alignment fault could happen first.  Every regidx
 * field below is a register the instruction uses; the CSR immediate (is_imm)
 * and the CSpecialRW SCR index are not registers, and cregidx fields only name
 * x8-x15. */
/* r names one of x16-x31, which do not exist on the RV32E register file */
val e16 : regidx -> bool
function e16(r) = rv32e_register_file & (r[4] == bitone)

val rv32e_illegal : ast -> bool
function rv32e_illegal(a) = {
  match a {
    /* base, M, Zicsr */
    UTYPE(_, rd, _)                => e16(rd),
    RISCV_JAL(_, rd)               => e16(rd),
    RISCV_JALR(_, rs1, rd)         => e16(rs1) | e16(rd),
    BTYPE(_, rs2, rs1, _)          => e16(rs1) | e16(rs2),
    ITYPE(_, rs1, rd, _)           => e16(rs1) | e16(rd),
    SHIFTIOP(_, rs1, rd, _)        => e16(rs1) | e16(rd),
    RTYPE(rs2, rs1, rd, _)         => e16(rs1) | e16(rs2) | e16(rd),
    LOAD(_, rs1, rd, _, _, _, _)   => e16(rs1) | e16(rd),
    STORE(_, rs2, rs1, _, _, _)    => e16(rs1) | e16(rs2),
    MUL(rs2, rs1, rd, _)           => e16(rs1) | e16(rs2) | e16(rd),
    DIV(rs2, rs1, rd, _)           => e16(rs1) | e16(rs2) | e16(rd),
    REM(rs2, rs1, rd, _)           => e16(rs1) | e16(rs2) | e16(rd),
    CSR(_, rs1, rd, is_imm, _)     => (not(is_imm) & e16(rs1)) | e16(rd),
    /* B (Zba/Zbb/Zbc/Zbs/Zbkb/Zbkx) */
    ZBA_RTYPE(rs2, rs1, rd, _)     => e16(rs1) | e16(rs2) | e16(rd),
    ZBB_RTYPE(rs2, rs1, rd, _)     => e16(rs1) | e16(rs2) | e16(rd),
    ZBB_EXTOP(rs1, rd, _)          => e16(rs1) | e16(rd),
    RISCV_RORI(_, rs1, rd)         => e16(rs1) | e16(rd),
    RISCV_REV8(rs1, rd)            => e16(rs1) | e16(rd),
    RISCV_ORCB(rs1, rd)            => e16(rs1) | e16(rd),
    RISCV_CPOP(rs1, rd)            => e16(rs1) | e16(rd),
    RISCV_CLZ(rs1, rd)             => e16(rs1) | e16(rd),
    RISCV_CTZ(rs1, rd)             => e16(rs1) | e16(rd),
    RISCV_CLMUL(rs2, rs1, rd)      => e16(rs1) | e16(rs2) | e16(rd),
    RISCV_CLMULH(rs2, rs1, rd)     => e16(rs1) | e16(rs2) | e16(rd),
    RISCV_CLMULR(rs2, rs1, rd)     => e16(rs1) | e16(rs2) | e16(rd),
    ZBS_IOP(_, rs1, rd, _)         => e16(rs1) | e16(rd),
    ZBS_RTYPE(rs2, rs1, rd, _)     => e16(rs1) | e16(rs2) | e16(rd),
    ZBKB_RTYPE(rs2, rs1, rd, _)    => e16(rs1) | e16(rs2) | e16(rd),
    RISCV_ZIP(rs1, rd)             => e16(rs1) | e16(rd),
    RISCV_UNZIP(rs1, rd)           => e16(rs1) | e16(rd),
    RISCV_BREV8(rs1, rd)           => e16(rs1) | e16(rd),
    RISCV_XPERM8(rs2, rs1, rd)     => e16(rs1) | e16(rs2) | e16(rd),
    RISCV_XPERM4(rs2, rs1, rd)     => e16(rs1) | e16(rs2) | e16(rd),
    /* A (kudu-fv riscv_insts_aext.sail) */
    LOADRES(_, _, rs1, _, rd)          => e16(rs1) | e16(rd),
    STORECON(_, _, rs2, rs1, _, rd)    => e16(rs1) | e16(rs2) | e16(rd),
    AMO(_, _, _, rs2, rs1, _, rd)      => e16(rs1) | e16(rs2) | e16(rd),
    /* CHERIoT */
    AUIPCC(_, cd)                  => e16(cd),
    AUICGP(_, cd)                  => e16(cd),
    CJAL(_, cd)                    => e16(cd),
    CJALR(_, cs1, cd)              => e16(cs1) | e16(cd),
    CGetPerm(rd, cs1)              => e16(cs1) | e16(rd),
    CGetType(rd, cs1)              => e16(cs1) | e16(rd),
    CGetBase(rd, cs1)              => e16(cs1) | e16(rd),
    CGetHigh(rd, cs1)              => e16(cs1) | e16(rd),
    CGetTop(rd, cs1)               => e16(cs1) | e16(rd),
    CGetLen(rd, cs1)               => e16(cs1) | e16(rd),
    CGetTag(rd, cs1)               => e16(cs1) | e16(rd),
    CGetAddr(rd, cs1)              => e16(cs1) | e16(rd),
    CSetHigh(cd, cs1, rs2)         => e16(cs1) | e16(rs2) | e16(cd),
    CSpecialRW(cd, _, cs1)         => e16(cs1) | e16(cd),
    CAndPerm(cd, cs1, rs2)         => e16(cs1) | e16(rs2) | e16(cd),
    CSub(rd, cs1, cs2)             => e16(cs1) | e16(cs2) | e16(rd),
    CIncAddr(cd, cs1, rs2)         => e16(cs1) | e16(rs2) | e16(cd),
    CIncAddrImmediate(cd, cs1, _)  => e16(cs1) | e16(cd),
    CSetAddr(cd, cs1, rs2)         => e16(cs1) | e16(rs2) | e16(cd),
    CSetBounds(cd, cs1, rs2)       => e16(cs1) | e16(rs2) | e16(cd),
    CSetBoundsImmediate(cd, cs1, _) => e16(cs1) | e16(cd),
    CSetBoundsExact(cd, cs1, rs2)  => e16(cs1) | e16(rs2) | e16(cd),
    CSetBoundsRoundDown(cd, cs1, rs2) => e16(cs1) | e16(rs2) | e16(cd),
    CClearTag(cd, cs1)             => e16(cs1) | e16(cd),
    CMove(cd, cs1)                 => e16(cs1) | e16(cd),
    CRRL(rd, rs1)                  => e16(rs1) | e16(rd),
    CRAM(rd, rs1)                  => e16(rs1) | e16(rd),
    CTestSubset(rd, cs1, cs2)      => e16(cs1) | e16(cs2) | e16(rd),
    CSEQX(rd, cs1, cs2)            => e16(cs1) | e16(cs2) | e16(rd),
    CSeal(cd, cs1, cs2)            => e16(cs1) | e16(cs2) | e16(cd),
    CUnseal(cd, cs1, cs2)          => e16(cs1) | e16(cs2) | e16(cd),
    LoadCapImm(cd, cs1, _)         => e16(cs1) | e16(cd),
    StoreCapImm(cs2, cs1, _)       => e16(cs1) | e16(cs2),
    /* compressed: only the full 5-bit register fields can name x16-x31 */
    C_ADDI(_, rsd)                 => e16(rsd),
    C_LI(_, rd)                    => e16(rd),
    C_LUI(_, rd)                   => e16(rd),
    C_SLLI(_, rsd)                 => e16(rsd),
    C_LWSP(_, rd)                  => e16(rd),
    C_SWSP(_, rs2)                 => e16(rs2),
    C_JR(rs1)                      => e16(rs1),
    C_JALR(rs1)                    => e16(rs1),
    C_MV(rd, rs2)                  => e16(rd) | e16(rs2),
    C_ADD(rsd, rs2)                => e16(rsd) | e16(rs2),
    C_CLCSP(cd, _)                 => e16(cd),
    C_CSCSP(cs2, _)                => e16(cs2),
    C_CJALR(cs1)                   => e16(cs1),
    C_CJR(cs1)                     => e16(cs1),
    /* compressed hints (C_ADDI_HINT, C_MV_HINT, C_ADD_HINT, C_SLLI_HINT, ...)
     * are never illegal: Kudu's compressed decoder zeroes their register
     * fields (NOP / add x0,x0,x0 / slli x0,x0,sh), so no x16-x31 is used */
    _                              => false
  }
}

function ext_decode_compressed(bv : bits(16)) -> ast = {
  let a : ast = match(encdec_compressed_capmode(bv)) {
    /* Use the default decoding for non-capmode encodings. */
    NOT_C_CAPMODE(_) => encdec_compressed(bv),
    C_CAPMODE_AST => C_CAPMODE_AST
  };
  if rv32e_illegal(a) then C_ILLEGAL(bv) else a
}

function ext_decode(bv : bits(32)) -> ast = {
  let a : ast = match(encdec_capmode(bv)) {
    /* Use the default decoding for non-capmode encodings. */
    NOT_CAPMODE(_) => encdec(bv),
    CAPMODE_AST => CAPMODE_AST
  };
  if rv32e_illegal(a) then ILLEGAL(bv) else a
}
