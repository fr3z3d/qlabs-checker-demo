/* qLABS address checker: logic only, no page code.
   Works in the browser (window.QChecker) and can be loaded by a test page.
   Nothing is stored. Each check calls public services directly from the visitor's browser.

   Status values: "exposed" | "not_detected" | "unknown" | "no_key" | "invalid"
   Rules (confirmed by Andrew Cheung, 01 Quantum, 17 Nov 2026):
   - Bitcoin Taproot (bc1p) shows the key in the address itself: always exposed.
   - Bitcoin P2PKH (1...) and P2WPKH (bc1q, 42 chars) reveal the key when the address first spends.
   - Bitcoin script addresses (3..., bc1q 62 chars: P2SH, P2WSH, often multisig) reveal their keys when they spend.
   - EVM: the key is revealed by the first signed transaction (nonce > 0). The same key controls the
     address on every EVM chain, so one exposed chain means exposed everywhere.
     Code at the address: EIP-7702 delegation (0xef0100...) means the owner signed, so exposed;
     any other code is a smart-contract wallet, so unknown (its signers' keys decide).
   - Solana: the address is the public key, so always exposed. Program-derived addresses (off the
     ed25519 curve) have no private key at all: "no_key".
   Everything is validated locally first (Base58Check, Bech32/Bech32m, EIP-55 checksums), so typos
   never reach the network. Seed phrases and private keys are recognised and never sent anywhere. */
(function (root) {
  "use strict";

  /* ---------- Endpoints: first one is used, the others are fallbacks (all allow browser calls, checked 18 Nov 2026) ---------- */
  const EVM_CHAINS = [
    { id: "hyperevm", label: "HyperEVM", urls: ["https://rpc.hyperliquid.xyz/evm", "https://hyperliquid.drpc.org", "https://rpc.hypurrscan.io"] },
    { id: "ethereum", label: "Ethereum", urls: ["https://ethereum-rpc.publicnode.com", "https://eth.drpc.org", "https://rpc.flashbots.net"] },
    { id: "arbitrum", label: "Arbitrum", urls: ["https://arbitrum-one-rpc.publicnode.com", "https://arb1.arbitrum.io/rpc", "https://arbitrum.drpc.org"] },
    { id: "base", label: "Base", urls: ["https://base-rpc.publicnode.com", "https://mainnet.base.org", "https://base.drpc.org"] },
    { id: "bsc", label: "BNB Chain", urls: ["https://bsc-rpc.publicnode.com", "https://bsc-dataseed.bnbchain.org", "https://bsc.drpc.org"] },
    { id: "optimism", label: "Optimism", urls: ["https://optimism-rpc.publicnode.com", "https://mainnet.optimism.io", "https://optimism.drpc.org"] },
    { id: "polygon", label: "Polygon", urls: ["https://polygon-bor-rpc.publicnode.com", "https://polygon.drpc.org"] },
  ];
  const BTC_APIS = ["https://mempool.space/api/address/", "https://blockstream.info/api/address/"];
  const HYPERCORE = "https://api.hyperliquid.xyz/info";
  const TIMEOUT_MS = 8000;

  /* Coins paid straight to a public key (P2PK, 2009-2010) don't show under the address view.
     Known cases are listed here so they are reported correctly. */
  const KNOWN_P2PK = {
    "1A1zP1eP5QGefi2DMPTfTL5SLmv7DivfNa": "This is the address of Bitcoin's first block. Its coins were paid straight to Satoshi's public key (P2PK), so that key has been public since 2009.",
  };

  /* ---------- Small crypto helpers (no libraries) ---------- */
  const K256 = [0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  function sha256(msg) {
    const bytes = Array.from(msg), len = bytes.length;
    bytes.push(0x80);
    while (bytes.length % 64 !== 56) bytes.push(0);
    const bits = len * 8;
    for (let i = 7; i >= 0; i--) bytes.push(i >= 4 ? Math.floor(bits / 2 ** (8 * i)) & 255 : (bits >>> (8 * i)) & 255);
    const H = [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
    const W = new Array(64);
    const rotr = (x, n) => (x >>> n) | (x << (32 - n));
    for (let off = 0; off < bytes.length; off += 64) {
      for (let i = 0; i < 16; i++) W[i] = (bytes[off + 4 * i] << 24) | (bytes[off + 4 * i + 1] << 16) | (bytes[off + 4 * i + 2] << 8) | bytes[off + 4 * i + 3];
      for (let i = 16; i < 64; i++) {
        const s0 = rotr(W[i - 15], 7) ^ rotr(W[i - 15], 18) ^ (W[i - 15] >>> 3);
        const s1 = rotr(W[i - 2], 17) ^ rotr(W[i - 2], 19) ^ (W[i - 2] >>> 10);
        W[i] = (W[i - 16] + s0 + W[i - 7] + s1) | 0;
      }
      let [a, b, c, d, e, f, g, h] = H;
      for (let i = 0; i < 64; i++) {
        const t1 = (h + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + ((e & f) ^ (~e & g)) + K256[i] + W[i]) | 0;
        const t2 = ((rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))) | 0;
        h = g; g = f; f = e; e = (d + t1) | 0; d = c; c = b; b = a; a = (t1 + t2) | 0;
      }
      H[0] = (H[0] + a) | 0; H[1] = (H[1] + b) | 0; H[2] = (H[2] + c) | 0; H[3] = (H[3] + d) | 0;
      H[4] = (H[4] + e) | 0; H[5] = (H[5] + f) | 0; H[6] = (H[6] + g) | 0; H[7] = (H[7] + h) | 0;
    }
    const out = [];
    for (const v of H) out.push((v >>> 24) & 255, (v >>> 16) & 255, (v >>> 8) & 255, v & 255);
    return out;
  }

  const MASK64 = (1n << 64n) - 1n;
  const KRC = [0x1n,0x8082n,0x800000000000808an,0x8000000080008000n,0x808bn,0x80000001n,0x8000000080008081n,0x8000000000008009n,0x8an,0x88n,0x80008009n,0x8000000an,0x8000808bn,0x800000000000008bn,0x8000000000008089n,0x8000000000008003n,0x8000000000008002n,0x8000000000000080n,0x800an,0x800000008000000an,0x8000000080008081n,0x8000000000008080n,0x80000001n,0x8000000080008008n];
  const KROT = [0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14];
  const rot64 = (v, n) => n === 0 ? v : (((v << BigInt(n)) | (v >> BigInt(64 - n))) & MASK64);
  function keccakF(A) {
    const C = new Array(5), B = new Array(25);
    for (let r = 0; r < 24; r++) {
      for (let x = 0; x < 5; x++) C[x] = A[x] ^ A[x + 5] ^ A[x + 10] ^ A[x + 15] ^ A[x + 20];
      for (let x = 0; x < 5; x++) { const D = C[(x + 4) % 5] ^ rot64(C[(x + 1) % 5], 1); for (let y = 0; y < 25; y += 5) A[x + y] ^= D; }
      for (let x = 0; x < 5; x++) for (let y = 0; y < 5; y++) B[y + 5 * ((2 * x + 3 * y) % 5)] = rot64(A[x + 5 * y], KROT[x + 5 * y]);
      for (let y = 0; y < 25; y += 5) for (let x = 0; x < 5; x++) A[x + y] = B[x + y] ^ ((B[(x + 1) % 5 + y] ^ MASK64) & B[(x + 2) % 5 + y]);
      A[0] ^= KRC[r];
    }
  }
  /* Keccak-256 as used by Ethereum (original padding, not SHA3). */
  function keccak256(msg) {
    const rate = 136, bytes = Array.from(msg);
    bytes.push(0x01);
    while (bytes.length % rate) bytes.push(0);
    bytes[bytes.length - 1] |= 0x80;
    const A = new Array(25).fill(0n);
    for (let off = 0; off < bytes.length; off += rate) {
      for (let i = 0; i < rate / 8; i++) {
        let lane = 0n;
        for (let j = 7; j >= 0; j--) lane = (lane << 8n) | BigInt(bytes[off + 8 * i + j]);
        A[i] ^= lane;
      }
      keccakF(A);
    }
    const out = [];
    for (let i = 0; i < 4; i++) for (let j = 0; j < 8; j++) out.push(Number((A[i] >> BigInt(8 * j)) & 255n));
    return out;
  }

  const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  function b58decode(s) {
    const bytes = [0];
    for (const c of s) {
      const v = B58.indexOf(c);
      if (v < 0) return null;
      let carry = v;
      for (let i = 0; i < bytes.length; i++) { carry += bytes[i] * 58; bytes[i] = carry & 255; carry >>= 8; }
      while (carry) { bytes.push(carry & 255); carry >>= 8; }
    }
    if (bytes.length === 1 && bytes[0] === 0) bytes.length = 0;
    for (const c of s) { if (c === "1") bytes.push(0); else break; }
    return bytes.reverse();
  }
  function b58encode(bytes) {
    let zeros = 0;
    while (zeros < bytes.length && bytes[zeros] === 0) zeros++;
    const digits = [];
    for (const b of bytes.slice(zeros)) {
      let carry = b;
      for (let i = 0; i < digits.length; i++) { carry += digits[i] << 8; digits[i] = carry % 58; carry = (carry / 58) | 0; }
      while (carry) { digits.push(carry % 58); carry = (carry / 58) | 0; }
    }
    return "1".repeat(zeros) + digits.reverse().map((d) => B58[d]).join("");
  }
  function b58checkOk(bytes) {
    if (!bytes || bytes.length < 5) return false;
    const body = bytes.slice(0, -4), sum = sha256(sha256(body));
    return sum.slice(0, 4).every((v, i) => v === bytes[bytes.length - 4 + i]);
  }

  const BECH = "qpzry9x8gf2tvdw0s3jn54khce6mua7l";
  const BECH_GEN = [0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3];
  function bechPolymod(values) {
    let chk = 1;
    for (const v of values) {
      const b = chk >> 25;
      chk = ((chk & 0x1ffffff) << 5) ^ v;
      for (let i = 0; i < 5; i++) if ((b >> i) & 1) chk ^= BECH_GEN[i];
    }
    return chk;
  }
  function bechDecode(s) {
    const pos = s.lastIndexOf("1");
    if (pos < 1 || pos + 7 > s.length || s.length > 90) return null;
    const hrp = s.slice(0, pos), data = [];
    for (const c of s.slice(pos + 1)) { const v = BECH.indexOf(c); if (v < 0) return null; data.push(v); }
    const exp = [];
    for (const c of hrp) exp.push(c.charCodeAt(0) >> 5);
    exp.push(0);
    for (const c of hrp) exp.push(c.charCodeAt(0) & 31);
    const pm = bechPolymod(exp.concat(data));
    const enc = pm === 1 ? "bech32" : pm === 0x2bc830a3 ? "bech32m" : null;
    return { hrp, data: data.slice(0, -6), enc };
  }
  function convertBits(data, from, to) {
    let acc = 0, bits = 0;
    const out = [], maxv = (1 << to) - 1;
    for (const v of data) {
      acc = (acc << from) | v; bits += from;
      while (bits >= to) { bits -= to; out.push((acc >> bits) & maxv); }
    }
    if (bits >= from || ((acc << (to - bits)) & maxv)) return null;
    return out;
  }

  /* ed25519: is this 32-byte value a point on the curve? Program-derived addresses are not. */
  const P25519 = (1n << 255n) - 19n;
  const md = (a) => ((a % P25519) + P25519) % P25519;
  function mpow(b, e) { let r = 1n; b = md(b); while (e > 0n) { if (e & 1n) r = (r * b) % P25519; b = (b * b) % P25519; e >>= 1n; } return r; }
  const ED_D = md(-121665n * mpow(121666n, P25519 - 2n));
  const SQRT_M1 = mpow(2n, (P25519 - 1n) / 4n);
  function onCurve(bytes) {
    let y = 0n;
    for (let i = 31; i >= 0; i--) y = (y << 8n) | BigInt(bytes[i]);
    const sign = y >> 255n;
    y &= (1n << 255n) - 1n;
    if (y >= P25519) return false;
    const y2 = (y * y) % P25519, u = md(y2 - 1n), v = md(ED_D * y2 + 1n);
    const v3 = (v * v % P25519) * v % P25519, v7 = (v3 * v3 % P25519) * v % P25519;
    let x = (u * v3 % P25519) * mpow(u * v7, (P25519 - 5n) / 8n) % P25519;
    const vx2 = v * x % P25519 * x % P25519;
    if (vx2 !== u) { if (vx2 === md(-u)) x = x * SQRT_M1 % P25519; else return false; }
    return !(x === 0n && sign === 1n);
  }

  function eip55(addr) {
    const lower = addr.slice(2).toLowerCase();
    const h = keccak256(Array.from(lower, (c) => c.charCodeAt(0)));
    let out = "0x";
    for (let i = 0; i < 40; i++) {
      const nib = (h[i >> 1] >> (i % 2 ? 0 : 4)) & 15;
      out += nib >= 8 ? lower[i].toUpperCase() : lower[i];
    }
    return out;
  }

  /* ---------- Detection: chain and address type from the text alone. No network. ---------- */
  const SECRET = "This looks like a private key or a recovery phrase. Never paste it into any website, including this one. We didn't send it anywhere. If someone asked you for it, it's a scam.";
  const unsupported = (name) => ({ kind: "invalid", reason: "This looks like a " + name + " address. This checker covers Bitcoin, EVM chains (HyperEVM, Ethereum, Arbitrum, Base, BNB Chain, Optimism, Polygon) and Solana." });

  function detect(raw) {
    const a = String(raw || "").trim().replace(/^(bitcoin|ethereum|solana):/i, "").replace(/\?.*$/, "");
    if (!a) return { kind: "empty" };

    if (/^([a-z]{3,8}\s+){11,23}[a-z]{3,8}$/.test(a.toLowerCase())) return { kind: "secret", reason: SECRET };

    if (/^0x[0-9a-fA-F]{40}$/.test(a)) {
      const body = a.slice(2);
      if (body !== body.toLowerCase() && body !== body.toUpperCase() && eip55(a) !== a)
        return { kind: "invalid", reason: "The capital letters in this address don't match its built-in checksum, so there is probably a typo. Copy it again from your wallet." };
      return { kind: "evm", address: a, type: "EVM account" };
    }
    if (/^(0x)?[0-9a-fA-F]{64}$/.test(a)) return { kind: "invalid", reason: "This is 64 characters long, like a transaction hash or a private key, not a wallet address. If it is a private key, never paste it anywhere." };

    const lower = a.toLowerCase();
    if (/^addr1/.test(lower)) return unsupported("Cardano");
    if (/^(cosmos|osmo|celestia|inj|sei|dydx|noble|atom)1/.test(lower)) return unsupported("Cosmos");
    if (/^(bitcoincash:)?[qp][a-z0-9]{41}$/.test(lower)) return unsupported("Bitcoin Cash");
    if (/^[a-z]{1,10}1[02-9ac-hj-np-z]{6,}$/.test(lower) && (a === lower || a === a.toUpperCase())) {
      const d = bechDecode(lower);
      if (!d || !d.enc) return { kind: "invalid", reason: "This address fails its built-in checksum, so there is probably a typo. Copy it again from your wallet." };
      if (d.hrp === "tb" || d.hrp === "bcrt") return { kind: "invalid", reason: "This is a Bitcoin testnet address. Test coins have no value; this checker covers Bitcoin mainnet." };
      if (d.hrp === "ltc") return unsupported("Litecoin");
      if (d.hrp !== "bc") return { kind: "invalid", reason: "We couldn't recognise this address. This checker covers Bitcoin, EVM chains and Solana." };
      const ver = d.data[0], prog = convertBits(d.data.slice(1), 5, 8);
      if (!prog || ver > 16) return { kind: "invalid", reason: "This Bitcoin address isn't valid. Check for a typo." };
      if (ver === 0 && d.enc === "bech32" && prog.length === 20) return { kind: "bitcoin", address: lower, type: "Native SegWit (bc1q)", script: "p2wpkh" };
      if (ver === 0 && d.enc === "bech32" && prog.length === 32) return { kind: "bitcoin", address: lower, type: "Script address (P2WSH, often multisig)", script: "p2wsh" };
      if (ver === 1 && d.enc === "bech32m" && prog.length === 32) return { kind: "bitcoin", address: lower, type: "Taproot (bc1p)", script: "p2tr" };
      return { kind: "invalid", reason: "This Bitcoin address isn't valid (wrong length or encoding for its type). Check for a typo." };
    }

    if (/^(EQ|UQ|kQ|0Q)[A-Za-z0-9_-]{46}$/.test(a)) return unsupported("TON");
    if (/^r[1-9A-HJ-NP-Za-km-z]{24,34}$/.test(a)) { const xb = b58decode(a); if (!xb || (xb.length !== 32 && !b58checkOk(xb))) return unsupported("XRP"); }

    if (/^[1-9A-HJ-NP-Za-km-z]{25,90}$/.test(a)) {
      const bytes = b58decode(a);
      if (bytes && bytes.length === 32) return { kind: "solana", address: a, type: "Solana account", bytes };
      if (bytes && bytes.length === 64) return { kind: "secret", reason: SECRET };
      if (bytes && (bytes.length === 37 || bytes.length === 38) && bytes[0] === 0x80 && b58checkOk(bytes)) return { kind: "secret", reason: SECRET };
      if (bytes && bytes.length === 25) {
        if (!b58checkOk(bytes)) return { kind: "invalid", reason: "This address fails its built-in checksum, so there is probably a typo. Copy it again from your wallet." };
        const v = bytes[0];
        if (v === 0x00) return { kind: "bitcoin", address: a, type: "Legacy (P2PKH, starts with 1)", script: "p2pkh" };
        if (v === 0x05) return { kind: "bitcoin", address: a, type: "Script address (P2SH, starts with 3)", script: "p2sh" };
        if (v === 0x6f || v === 0xc4) return { kind: "invalid", reason: "This is a Bitcoin testnet address. Test coins have no value; this checker covers Bitcoin mainnet." };
        if (v === 0x30 || v === 0x32) return unsupported("Litecoin");
        if (v === 0x1e || v === 0x16) return unsupported("Dogecoin");
        if (v === 0x41) return unsupported("Tron");
      }
    }
    return { kind: "invalid", reason: "We couldn't recognise this as a Bitcoin, EVM or Solana address. Check that you copied all of it." };
  }

  /* ---------- Network ---------- */
  async function fetchJson(url, opts) {
    const ctrl = typeof AbortController !== "undefined" ? new AbortController() : null;
    const t = ctrl ? setTimeout(() => ctrl.abort(), TIMEOUT_MS) : null;
    try {
      const r = await fetch(url, Object.assign({ signal: ctrl && ctrl.signal, credentials: "omit", referrerPolicy: "no-referrer" }, opts || {}));
      const text = await r.text();
      if (!r.ok) { const e = new Error(text.slice(0, 200) || ("HTTP " + r.status)); e.status = r.status; throw e; }
      return JSON.parse(text);
    } finally { if (t) clearTimeout(t); }
  }

  /* Tries each URL in turn until one answers. A 400 (bad request) is final; anything else moves on. */
  async function withFallback(urls, fn) {
    let last;
    for (const u of urls) {
      try { return await fn(u); }
      catch (e) { last = e; if (e.status === 400) throw e; }
    }
    throw last || new Error("No service answered");
  }

  async function rpc(url, calls) {
    const body = calls.map((c, i) => ({ jsonrpc: "2.0", id: i + 1, method: c[0], params: c[1] }));
    const res = await fetchJson(url, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(body) });
    const arr = Array.isArray(res) ? res : [res];
    return calls.map((_, i) => {
      const hit = arr.find((x) => x && x.id === i + 1);
      if (!hit || hit.error || typeof hit.result !== "string") throw new Error((hit && hit.error && hit.error.message) || "No answer from the network");
      return hit.result;
    });
  }

  /* ---------- Checks ---------- */
  async function checkEvmChain(address, chain) {
    try {
      const [nonceHex, code] = await withFallback(chain.urls, (u) => rpc(u, [
        ["eth_getTransactionCount", [address, "latest"]],
        ["eth_getCode", [address, "latest"]],
      ]));
      const nonce = parseInt(nonceHex, 16) || 0;
      const c = (code || "0x").toLowerCase();
      if (c.startsWith("0xef0100")) return { chain: chain.label, status: "exposed", nonce, why: "This account delegated to a smart contract (EIP-7702), which the owner had to sign." };
      if (c !== "0x") return { chain: chain.label, status: "unknown", contract: true, why: "This is a smart contract here (for example a multisig or smart wallet). Whether it is exposed depends on the keys that control it." };
      if (nonce > 0) return { chain: chain.label, status: "exposed", nonce, why: "This account has sent " + nonce.toLocaleString("en-US") + (nonce === 1 ? " transaction" : " transactions") + " here. The first one revealed its public key." };
      return { chain: chain.label, status: "not_detected", why: "No transactions sent from this account here." };
    } catch (e) {
      return { chain: chain.label, status: "unknown", failed: true, why: "We couldn't reach " + chain.label + " just now.", error: String(e.message || e) };
    }
  }

  /* HyperCore: only says whether an account exists there. Trades can be signed by an API wallet,
     so HyperCore activity alone is not counted as exposure (open question to Andrew, 18 Nov). */
  async function checkHyperCore(address) {
    try {
      const r = await fetchJson(HYPERCORE, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ type: "userRole", user: address.toLowerCase() }) });
      return { role: (r && r.role) || "unknown" };
    } catch (e) { return { role: "unknown", error: String(e.message || e) }; }
  }

  async function checkEvm(d) {
    const [core, ...chains] = await Promise.all([checkHyperCore(d.address), ...EVM_CHAINS.map((c) => checkEvmChain(d.address, c))]);
    let status = "not_detected";
    if (chains.some((c) => c.status === "exposed")) status = "exposed";
    else if (chains.some((c) => c.status === "unknown")) status = "unknown";
    const notes = [];
    const exposedOn = chains.filter((c) => c.status === "exposed").map((c) => c.chain);
    if (status === "exposed" && exposedOn.length < chains.length) notes.push("The same key controls this address on every EVM chain, so it is exposed on all of them, including chains where it hasn't sent anything yet.");
    if (status === "unknown" && chains.some((c) => c.contract)) notes.push("Smart-contract wallets are only as strong as the keys that sign for them. Check those signer addresses too.");
    if (status === "unknown" && chains.every((c) => !c.contract) && chains.some((c) => c.failed)) notes.push("Some networks didn't answer, so we can't give a full result. Try again in a minute.");
    if (status === "not_detected" && core.role === "user") notes.push("This address has a Hyperliquid (HyperCore) account. Trades there can be signed by an API wallet, so we don't count them here.");
    if (core.role === "agent") notes.push("This address is a Hyperliquid API wallet: it signs trades for another account.");
    return { status, chainLabel: "EVM", type: d.type, chains, notes, family: "evm", hypercoreRole: core.role, exposedOn };
  }

  async function checkBitcoin(d) {
    const base = { chainLabel: "Bitcoin", type: d.type, family: "bitcoin" };
    if (d.script === "p2tr") {
      return Object.assign(base, { status: "exposed", notes: [],
        chains: [{ chain: "Bitcoin", status: "exposed", why: "Taproot addresses contain the public key itself, so it is visible from the moment the address exists." }] });
    }
    if (KNOWN_P2PK[d.address]) {
      return Object.assign(base, { status: "exposed", notes: [], chains: [{ chain: "Bitcoin", status: "exposed", why: KNOWN_P2PK[d.address] }] });
    }
    let info;
    try { info = await withFallback(BTC_APIS, (u) => fetchJson(u + encodeURIComponent(d.address))); }
    catch (e) {
      if (e.status === 400) return { status: "invalid", reason: "This isn't a valid Bitcoin address. Check for a typo." };
      return Object.assign(base, { status: "unknown", notes: [], error: String(e.message || e),
        chains: [{ chain: "Bitcoin", status: "unknown", failed: true, why: "We couldn't reach mempool.space or blockstream.info just now. Try again in a minute." }] });
    }
    const cs = info.chain_stats || {}, ms = info.mempool_stats || {};
    const spent = (cs.spent_txo_count || 0) + (ms.spent_txo_count || 0);
    const txs = (cs.tx_count || 0) + (ms.tx_count || 0);
    const balanceSats = (cs.funded_txo_sum || 0) - (cs.spent_txo_sum || 0) + (ms.funded_txo_sum || 0) - (ms.spent_txo_sum || 0);
    const scriptAddr = d.script === "p2sh" || d.script === "p2wsh";
    let status, why;
    if (spent > 0) {
      status = "exposed";
      why = scriptAddr ? "This address has spent before. Spending revealed the keys behind it." : "This address has spent before. The first spend revealed its public key.";
    } else if (txs === 0) {
      status = "not_detected"; why = "This address has never been used on-chain.";
    } else {
      status = "not_detected"; why = "This address has received coins but never spent, so its public key is still hidden.";
    }
    const notes = [];
    if (status === "exposed" && balanceSats > 0) notes.push("It still holds " + formatBtc(balanceSats) + " BTC. Coins at an exposed address are the ones a future quantum computer could target first.");
    if (status === "exposed" && balanceSats === 0) notes.push("It holds no coins now, so nothing here could be taken. Avoid sending new coins to it.");
    if (status === "not_detected" && txs > 0) notes.push("Keep it that way: when you spend, send any change to a fresh address rather than back to this one.");
    if (scriptAddr && status === "not_detected") notes.push("This is a script address (often multisig). Its keys stay hidden until it spends, but the same keys may be exposed elsewhere.");
    return Object.assign(base, { status, balanceSats, chains: [{ chain: "Bitcoin", status, why }], notes });
  }

  function checkSolana(d) {
    if (!onCurve(d.bytes)) {
      return { status: "no_key", chainLabel: "Solana", type: "Program-derived address (PDA)", family: "solana",
        chains: [{ chain: "Solana", status: "no_key", why: "This address has no private key: a program controls it (for example a token account or a protocol vault). There is no public key to expose." }],
        notes: ["Whoever controls that program, such as an upgrade key, still matters. Check the owner's wallet address instead."] };
    }
    return { status: "exposed", chainLabel: "Solana", type: d.type, family: "solana",
      chains: [{ chain: "Solana", status: "exposed", why: "A Solana address is the public key itself, so it is always visible." }],
      notes: ["This is true of every Solana wallet, by design. Solana developers are working on a staged move to post-quantum signatures."] };
  }

  function formatBtc(sats) {
    const btc = sats / 1e8;
    return btc.toLocaleString("en-US", { minimumFractionDigits: btc < 1 ? 4 : 2, maximumFractionDigits: 8 });
  }

  async function check(raw) {
    const d = detect(raw);
    if (d.kind === "empty") return { status: "invalid", reason: "Paste an address to check." };
    if (d.kind === "secret") return { status: "invalid", secret: true, reason: d.reason };
    if (d.kind === "invalid") return { status: "invalid", reason: d.reason };
    if (d.kind === "evm") return checkEvm(d);
    if (d.kind === "bitcoin") return checkBitcoin(d);
    return checkSolana(d);
  }

  /* Anonymous totals only: chain family and result, never the address. Works with Plausible or GA4 if the site has one. */
  function track(result) {
    const props = { family: result.family || "none", result: result.secret ? "secret_blocked" : result.status };
    try { if (typeof root.plausible === "function") root.plausible("Address check", { props }); } catch (e) {}
    try { if (typeof root.gtag === "function") root.gtag("event", "address_check", props); } catch (e) {}
  }

  root.QChecker = { detect, check, track, EVM_CHAINS, BTC_APIS, HYPERCORE,
    _: { sha256, keccak256, eip55, b58decode, b58encode, b58checkOk, bechDecode, onCurve } };
})(typeof window !== "undefined" ? window : globalThis);
