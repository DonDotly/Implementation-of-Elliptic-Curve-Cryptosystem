"""
ECIES-like implementation (Elliptic Curve Cryptosystem)
- Curve arithmetic over prime field (Weierstrass y^2 = x^3 + a*x + b mod p)
- Uses secp256k1 parameters by default (can be changed)
- Encrypt/Decrypt uses ephemeral ECDH -> HKDF(SHA256) -> AES-GCM

Requires: cryptography (pip install cryptography)

Author: ChatGPT (GPT-5 Thinking mini)
"""

import os
import hashlib
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.hkdf import HKDF
from cryptography.hazmat.primitives import hashes

# ----------------------
# --- Curve utilities
# ----------------------

class Curve:
    def __init__(self, name, p, a, b, Gx, Gy, n, h=1):
        self.name = name
        self.p = p  # prime
        self.a = a
        self.b = b
        self.G = (Gx, Gy)
        self.n = n  # order
        self.h = h  # cofactor

# secp256k1 parameters (widely used)
secp256k1 = Curve(
    name="secp256k1",
    p=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
    a=0,
    b=7,
    Gx=0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    Gy=0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
    h=1
)

O = None  # point at infinity represented as None

def is_on_curve(curve, P):
    if P is None:
        return True
    x, y = P
    p = curve.p
    return (y*y - (x*x*x + curve.a * x + curve.b)) % p == 0

def inv_mod(x, p):
    """Modular inverse assuming p prime (use pow for speed/robustness)."""
    return pow(x, p - 2, p)

def point_add(curve, P, Q):
    """Add two points P and Q in affine coordinates."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    p = curve.p

    if x1 == x2 and (y1 != y2 % p):
        return O  # P + (-P) = O

    if P == Q:
        # doubling
        if y1 % p == 0:
            return O
        num = (3 * x1 * x1 + curve.a) % p
        den = inv_mod((2 * y1) % p, p)
        lam = (num * den) % p
    else:
        if (x2 - x1) % p == 0:
            return O
        lam = ((y2 - y1) * inv_mod((x2 - x1) % p, p)) % p

    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def scalar_mult(curve, k, P):
    """Scalar multiplication k * P using double-and-add (left-to-right)."""
    if k % curve.n == 0 or P is None:
        return O
    if k < 0:
        # handle negative scalar: -k * P = k * (-P)
        return scalar_mult(curve, -k, (P[0], (-P[1]) % curve.p))
    result = O
    addend = P
    while k:
        if k & 1:
            result = point_add(curve, result, addend)
        addend = point_add(curve, addend, addend)
        k >>= 1
    return result

# ----------------------
# --- Key generation
# ----------------------

def generate_keypair(curve=secp256k1):
    """Return (private_int, public_point). Private in [1, n-1]."""
    private = int.from_bytes(os.urandom(curve.n.bit_length() // 8 + 8), "big") % (curve.n - 1) + 1
    public = scalar_mult(curve, private, curve.G)
    return private, public

# ----------------------
# --- ECIES (ECDH + KDF + AES-GCM)
# ----------------------

def point_to_bytes(P, curve=secp256k1):
    """Serialize point to bytes: compressed form (0x02/0x03 + x)."""
    if P is None:
        return b"\x00"
    x, y = P
    xb = x.to_bytes((curve.p.bit_length() + 7) // 8, "big")
    prefix = b"\x02" if (y % 2 == 0) else b"\x03"
    return prefix + xb

def bytes_to_point(b, curve=secp256k1):
    """Deserialize compressed point. Only supports standard compressed format."""
    if b == b"\x00":
        return O
    prefix = b[0]
    xb = int.from_bytes(b[1:], "big")
    p = curve.p
    # recover y from x: y^2 = x^3 + a*x + b mod p
    rhs = (xb * xb * xb + curve.a * xb + curve.b) % p
    # compute modular sqrt; for secp256k1 p % 4 == 3 so sqrt = rhs^((p+1)/4)
    y = pow(rhs, (p + 1) // 4, p)
    if (y % 2 == 0 and prefix == 3) or (y % 2 == 1 and prefix == 2):
        y = (-y) % p
    return (xb, y)

def derive_key(shared_point, info=b"", key_len=32):
    """Derive symmetric key bytes from shared EC point using HKDF-SHA256."""
    if shared_point is None:
        raise ValueError("Invalid shared point")
    # Use x coordinate only
    x = shared_point[0]
    x_bytes = x.to_bytes((x.bit_length() + 7) // 8 or 1, "big")
    hkdf = HKDF(
        algorithm=hashes.SHA256(),
        length=key_len,
        salt=None,
        info=info,
    )
    return hkdf.derive(x_bytes)

def encrypt(curve, recipient_pub_point, plaintext, aad=b""):
    """
    ECIES encrypt:
    - Generate ephemeral keypair (r, R)
    - Shared = r * recipient_pub_point
    - Symmetric key = KDF(shared)
    - AES-GCM encrypt plaintext with key
    Return: dict with ephemeral public (bytes), nonce, ciphertext, tag (AESGCM outputs tag appended to ciphertext)
    """
    # ephemeral key
    r, R = generate_keypair(curve)
    shared = scalar_mult(curve, r, recipient_pub_point)
    key = derive_key(shared, info=b"ECIES" + curve.name.encode())
    aesgcm = AESGCM(key)
    nonce = os.urandom(12)
    ct = aesgcm.encrypt(nonce, plaintext, aad)
    return {
        "ephemeral_pub": point_to_bytes(R, curve),
        "nonce": nonce,
        "ciphertext": ct,
    }

def decrypt(curve, recipient_priv_int, enc_obj, aad=b""):
    """
    ECIES decrypt:
    - Load ephemeral public point
    - Shared = recipient_priv * ephemeral_pub
    - KDF -> AES-GCM decrypt
    """
    R = bytes_to_point(enc_obj["ephemeral_pub"], curve)
    shared = scalar_mult(curve, recipient_priv_int, R)
    key = derive_key(shared, info=b"ECIES" + curve.name.encode())
    aesgcm = AESGCM(key)
    plaintext = aesgcm.decrypt(enc_obj["nonce"], enc_obj["ciphertext"], aad)
    return plaintext

# ----------------------
# --- Utility helpers / example
# ----------------------

def pubkey_to_hex(P, curve=secp256k1):
    return point_to_bytes(P, curve).hex()

def demo():
    print("Curve:", secp256k1.name)
    # Generate recipient keypair
    priv_rec, pub_rec = generate_keypair(secp256k1)
    print("Recipient priv (hex):", hex(priv_rec))
    print("Recipient pub (compressed hex):", pubkey_to_hex(pub_rec))

    # message
    message = b"Hello ECIES! This is a secret message."
    aad = b"example-aad"  # optional authenticated data

    # encrypt
    enc = encrypt(secp256k1, pub_rec, message, aad=aad)
    print("\nEncrypted object keys:", list(enc.keys()))
    print("Ephemeral pub (hex):", enc["ephemeral_pub"].hex())
    print("Nonce (hex):", enc["nonce"].hex())
    print("Ciphertext (hex, includes tag):", enc["ciphertext"].hex())

    # decrypt
    recovered = decrypt(secp256k1, priv_rec, enc, aad=aad)
    print("\nDecrypted message:", recovered)
    assert recovered == message
    print("Decryption successful!")

if __name__ == "__main__":
    demo()
