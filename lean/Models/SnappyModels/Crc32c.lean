namespace Snappy.Crc32c.Image

/-- The 20 little-endian ARM64 instructions of the local CRC-32C routine. -/
def arm64Words : List UInt32 := [
  0xa9400c02, 0x8b030043, 0x10005444, 0x12800005,
  0xeb03005f, 0x540000e2, 0x38401446, 0x4a0500c6,
  0x12001cc6, 0xb8667886, 0x4a4520c5, 0x17fffff9,
  0x2a2503e5, 0x13853ca5, 0x529d5b06, 0x72b45046,
  0x0b0600a5, 0xf9000025, 0xd2800000, 0xd65f03c0
]

end Snappy.Crc32c.Image
