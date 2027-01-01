//! Pinned Lean 4.36.0 vlean addresses for reserved primitives, literal support, and standard axioms.

use super::poseidon2::Digest;

/// Number of canonical Lean 4.36.0 pins tracked in [`PINNED_DIGESTS`].
pub const PIN_COUNT: usize = 52;

/// Lean 4.36.0 canonical addresses for the reserved vlean pins, `List`, `propext`, and `Classical.choice`,
/// indexed by [`PinId::index`].
pub const PINNED_DIGESTS: [Digest; PIN_COUNT] = [
    // 0: Nat
    [
        0x6f27acdb, 0x3c422c6f, 0x70f5b206, 0x3f135a7f, 0x4da7ddc8, 0x3e1dbd47, 0x03005878,
        0x2cddbd1a,
    ],
    // 1: Nat.zero
    [
        0x067e6509, 0x08db2166, 0x46b8bc92, 0x4b7ceb5a, 0x44c15b06, 0x48b673e6, 0x3da9baca,
        0x45bf84a1,
    ],
    // 2: Nat.succ
    [
        0x21ae843d, 0x5dbcf1fd, 0x2be6e1fb, 0x13ec5ebf, 0x43a3cebd, 0x39a15439, 0x5306a63b,
        0x4e5dddb6,
    ],
    // 3: Bool.true
    [
        0x443a8d30, 0x676465b8, 0x4b567077, 0x380e8a18, 0x2bbc15ca, 0x705d46f7, 0x18be376d,
        0x28225a46,
    ],
    // 4: Bool.false
    [
        0x461b5908, 0x5896417f, 0x0418f252, 0x3a3d07bc, 0x56c31c2e, 0x606c5342, 0x10b64047,
        0x6e43c708,
    ],
    // 5: String
    [
        0x41a5c923, 0x2cb47539, 0x692f326d, 0x68784b8c, 0x05d16014, 0x2effddf0, 0x584aa1bb,
        0x273d5518,
    ],
    // 6: String.ofList
    [
        0x58ec9073, 0x41720b70, 0x2a769c01, 0x771f6ccf, 0x692c0605, 0x2a84f63f, 0x28fee82a,
        0x1f518cf9,
    ],
    // 7: Char
    [
        0x7182936a, 0x090895a6, 0x6dc92e27, 0x2d528e3c, 0x4990d9c1, 0x3ca14f64, 0x4052a6d1,
        0x6cf88d7a,
    ],
    // 8: Char.ofNat
    [
        0x113b294c, 0x08c147e5, 0x317f9ac3, 0x15e0c959, 0x75c1a9eb, 0x66c01ca1, 0x20b45da3,
        0x22cb2990,
    ],
    // 9: List
    [
        0x3d858269, 0x456d813d, 0x70e567a9, 0x05577f6e, 0x6d10be8f, 0x2067a402, 0x4a60b2ed,
        0x11427e60,
    ],
    // 10: List.nil
    [
        0x52ba2173, 0x64fed005, 0x5b60eff7, 0x3ae070ff, 0x5e064a91, 0x511f1587, 0x5a804fbc,
        0x4f807c67,
    ],
    // 11: List.cons
    [
        0x5c85deeb, 0x42482d67, 0x66ef167c, 0x2d448f09, 0x46449224, 0x03682f5e, 0x435a68a5,
        0x5dd4e83a,
    ],
    // 12: Eq
    [
        0x1fce7e6a, 0x003340a7, 0x377895d4, 0x1d8aef50, 0x456b219b, 0x7235ee92, 0x08db2519,
        0x42584c2e,
    ],
    // 13: eagerReduce
    [
        0x0e8f470a, 0x2f2e059d, 0x3c5cfabb, 0x30d1e287, 0x3f1cdc23, 0x4069a875, 0x3bc73d24,
        0x48a615da,
    ],
    // 14: Nat.add
    [
        0x40e8ae48, 0x22a2b2e7, 0x2a44915d, 0x1dacf6ac, 0x3466832e, 0x29d3d493, 0x48ba6008,
        0x605bf4cf,
    ],
    // 15: Nat.ble
    [
        0x230beea7, 0x64cf0a0e, 0x4fa955d1, 0x7459b61e, 0x1d94e64d, 0x5cd366e7, 0x1bfd2bc0,
        0x6d4e3f90,
    ],
    // 16: Nat.beq
    [
        0x14fe9ceb, 0x42d5e7ee, 0x060691d6, 0x1b0bccac, 0x04c7d843, 0x44cc4b42, 0x6bf67113,
        0x23e63b91,
    ],
    // 17: Nat.sub
    [
        0x1bbdfcc2, 0x505c7d6b, 0x25c9c152, 0x609885ba, 0x44ebfb94, 0x61ba5dd9, 0x2eec8d87,
        0x58fbe378,
    ],
    // 18: Nat.mul
    [
        0x57fef694, 0x2235d878, 0x52bf2adb, 0x33ba01d8, 0x1f66dc63, 0x6944cf7c, 0x4980f6d2,
        0x181735b7,
    ],
    // 19: Nat.div
    [
        0x14ed63ce, 0x4e6be66e, 0x6225147f, 0x369c29eb, 0x34006ce2, 0x31b877af, 0x5cad1c36,
        0x06f0f4be,
    ],
    // 20: Nat.mod
    [
        0x769ad618, 0x208d9a10, 0x13b2c440, 0x60ffb9f6, 0x0347989c, 0x16accb02, 0x67215258,
        0x32b45f78,
    ],
    // 21: Nat.gcd
    [
        0x3a77af57, 0x4e1ec120, 0x59a91a8e, 0x5bd098d2, 0x764467c1, 0x0436b630, 0x4c2ec55e,
        0x67419b46,
    ],
    // 22: Nat.pow
    [
        0x5887f1d7, 0x1703deec, 0x71c868e2, 0x4f2c733d, 0x0573de81, 0x66f0abd9, 0x1ec8e3ba,
        0x7034ce8b,
    ],
    // 23: Nat.land
    [
        0x3f20a2c0, 0x13bd9e74, 0x146c16ed, 0x2595ef54, 0x1a8f4edf, 0x0e05fb0f, 0x020066fa,
        0x513a4e34,
    ],
    // 24: Nat.lor
    [
        0x1f1115ec, 0x047fc9fb, 0x56dea3cf, 0x6ae58e7a, 0x4f667278, 0x03a4a2fb, 0x77164052,
        0x23e4686a,
    ],
    // 25: Nat.xor
    [
        0x76c03bcb, 0x14f4990b, 0x034d63ea, 0x2142793a, 0x4d0b75f9, 0x204adcd9, 0x31e65a9e,
        0x447636b3,
    ],
    // 26: Nat.shiftLeft
    [
        0x512f2d48, 0x048553db, 0x3732786b, 0x086be7ba, 0x6b5a482e, 0x19b50257, 0x25e6c991,
        0x0c330667,
    ],
    // 27: Nat.shiftRight
    [
        0x480fbffe, 0x6e18345c, 0x3a5b3f9c, 0x66c267e0, 0x08b4f45d, 0x221d3e75, 0x1702bea8,
        0x1739c84b,
    ],
    // 28: Quot
    [
        0x03622d01, 0x51113bbf, 0x3758a692, 0x0c5f9530, 0x754ef98c, 0x7384ee41, 0x714a8cf5,
        0x4b22aca8,
    ],
    // 29: Quot.mk
    [
        0x3f5a07b9, 0x632e09d5, 0x5ff56ac7, 0x431eb793, 0x52cc4cff, 0x0554e551, 0x216164a1,
        0x1e6deb89,
    ],
    // 30: Quot.lift
    [
        0x756fdd83, 0x3267567b, 0x6a6f3ef4, 0x043dfbf5, 0x0e19c261, 0x22a84114, 0x37955bd0,
        0x0ba36d5f,
    ],
    // 31: Quot.ind
    [
        0x27f293e5, 0x1f8b01d3, 0x60547bce, 0x120922da, 0x37c9962d, 0x54677adc, 0x5fa5dfcf,
        0x5031fc29,
    ],
    // 32: Quot.sound
    [
        0x194c418f, 0x2ddc8880, 0x28cf4061, 0x091a7188, 0x025ab097, 0x36d184bb, 0x490a0b51,
        0x2f7427c8,
    ],
    // 33: optParam
    [
        0x11f90570, 0x550310ab, 0x35ad0574, 0x55463be3, 0x565b668f, 0x718c745b, 0x23013038,
        0x5820da62,
    ],
    // 34: autoParam
    [
        0x14144818, 0x47c8b2e3, 0x12d35dec, 0x5c33ff73, 0x6b3cf551, 0x54b0a32b, 0x3d67c3f4,
        0x4b55144d,
    ],
    // 35: outParam
    [
        0x3ccec9b3, 0x5afb3509, 0x42a306ba, 0x5249d5bf, 0x0737354f, 0x0db3e634, 0x62b8fcdc,
        0x35010d8c,
    ],
    // 36: semiOutParam
    [
        0x05d0a43e, 0x3b05b55b, 0x0c8a73d7, 0x40bce733, 0x72122ec1, 0x1751da93, 0x2127f4d6,
        0x60560b04,
    ],
    // 37: propext
    [
        0x76f1e97f, 0x01a1cc48, 0x3784e2a9, 0x6c6400c2, 0x7505e108, 0x7211bd60, 0x446b4633,
        0x0b1e9bc4,
    ],
    // 38: Classical.choice
    [
        0x060a036f, 0x61da9c9d, 0x1e07c555, 0x315561cf, 0x5d99b2a8, 0x46b8d9f2, 0x670066a3,
        0x46c33bbc,
    ],
    // 39: Nat.rec
    [
        0x12c0e699, 0x67caac45, 0x4bcac4f9, 0x1348aea3, 0x17a3c8c2, 0x1a411710, 0x5f9627e8,
        0x55e1ac20,
    ],
    // 40: Eq.refl
    [
        0x588b7653, 0x343e6c9b, 0x51ce08f2, 0x32cc19ef, 0x207b9e54, 0x64dce202, 0x2d886ad5,
        0x19739dc1,
    ],
    // 41: Eq.rec
    [
        0x4bf27fc6, 0x4c79f90c, 0x008b0564, 0x2ef54488, 0x40c91bf6, 0x3fb9c337, 0x455ea7c2,
        0x2fdc5f40,
    ],
    // 42: False
    [
        0x1539c52e, 0x00583ef2, 0x4a4b5fab, 0x1066d1bd, 0x2686f0e3, 0x2b6dcffa, 0x3edb7906,
        0x0afefc32,
    ],
    // 43: False.rec
    [
        0x47f8e568, 0x1638a2b3, 0x6288eb52, 0x526e5057, 0x513d34b3, 0x3d60e75e, 0x6715b70f,
        0x63a56ebf,
    ],
    // 44: Empty
    [
        0x62dcf957, 0x46d09207, 0x1f5ee8be, 0x3c6e8c49, 0x422bbc36, 0x524480ed, 0x25018cd1,
        0x021af748,
    ],
    // 45: Empty.rec
    [
        0x0f1f19d8, 0x6fdf9bc0, 0x5f72e8e6, 0x75356503, 0x0fe9b736, 0x220aab80, 0x07fd24c6,
        0x37013b05,
    ],
    // 46: Iff
    [
        0x24a05914, 0x66c81411, 0x74e36d9d, 0x10a5dce3, 0x6a92e802, 0x0b2bd500, 0x33b3018b,
        0x530e6513,
    ],
    // 47: Iff.intro
    [
        0x2bd359b1, 0x2d810fdb, 0x06b84924, 0x18c76b82, 0x0aa64fa4, 0x5282424a, 0x3098ee18,
        0x6d04db2a,
    ],
    // 48: Iff.rec
    [
        0x06a9eab5, 0x76a9740d, 0x0ea8919b, 0x02235feb, 0x5c60198c, 0x746a4886, 0x5ab28bdf,
        0x6f4e722a,
    ],
    // 49: Nonempty
    [
        0x441a8399, 0x03294d30, 0x57df3315, 0x21836718, 0x69344f66, 0x7542ad55, 0x410bd1ff,
        0x451ed72b,
    ],
    // 50: Nonempty.intro
    [
        0x32f1a21b, 0x38f48f8a, 0x68307f92, 0x311d20d2, 0x1d386e09, 0x23ec911d, 0x739cb340,
        0x5b711eb3,
    ],
    // 51: Nonempty.rec
    [
        0x7647b7fc, 0x6f0c5934, 0x47ab75e3, 0x6de9ef04, 0x66328ac8, 0x06b3016f, 0x63fbc3f7,
        0x0fcbef50,
    ],
];

/// Bit positions for the three standard axioms in `allowed_axioms_mask`.
pub const AXIOM_PROPEXT: u8 = 1 << 0;
pub const AXIOM_CLASSICAL_CHOICE: u8 = 1 << 1;
pub const AXIOM_QUOT_SOUND: u8 = 1 << 2;

/// Borrow-free identifier for each canonical Lean 4.36.0 pinned declaration in [`PINNED_DIGESTS`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PinId {
    Nat,
    NatZero,
    NatSucc,
    BoolTrue,
    BoolFalse,
    String,
    StringOfList,
    Char,
    CharOfNat,
    List,
    ListNil,
    ListCons,
    Eq,
    EagerReduce,
    NatAdd,
    NatBle,
    NatBeq,
    NatSub,
    NatMul,
    NatDiv,
    NatMod,
    NatGcd,
    NatPow,
    NatLand,
    NatLor,
    NatXor,
    NatShiftLeft,
    NatShiftRight,
    Quot,
    QuotMk,
    QuotLift,
    QuotInd,
    QuotSound,
    OptParam,
    AutoParam,
    OutParam,
    SemiOutParam,
    Propext,
    ClassicalChoice,
    NatRec,
    EqRefl,
    EqRec,
    False,
    FalseRec,
    Empty,
    EmptyRec,
    Iff,
    IffIntro,
    IffRec,
    Nonempty,
    NonemptyIntro,
    NonemptyRec,
}

impl PinId {
    /// Index of this pin in [`PINNED_DIGESTS`].
    pub const fn index(self) -> usize {
        match self {
            PinId::Nat => 0,
            PinId::NatZero => 1,
            PinId::NatSucc => 2,
            PinId::BoolTrue => 3,
            PinId::BoolFalse => 4,
            PinId::String => 5,
            PinId::StringOfList => 6,
            PinId::Char => 7,
            PinId::CharOfNat => 8,
            PinId::List => 9,
            PinId::ListNil => 10,
            PinId::ListCons => 11,
            PinId::Eq => 12,
            PinId::EagerReduce => 13,
            PinId::NatAdd => 14,
            PinId::NatBle => 15,
            PinId::NatBeq => 16,
            PinId::NatSub => 17,
            PinId::NatMul => 18,
            PinId::NatDiv => 19,
            PinId::NatMod => 20,
            PinId::NatGcd => 21,
            PinId::NatPow => 22,
            PinId::NatLand => 23,
            PinId::NatLor => 24,
            PinId::NatXor => 25,
            PinId::NatShiftLeft => 26,
            PinId::NatShiftRight => 27,
            PinId::Quot => 28,
            PinId::QuotMk => 29,
            PinId::QuotLift => 30,
            PinId::QuotInd => 31,
            PinId::QuotSound => 32,
            PinId::OptParam => 33,
            PinId::AutoParam => 34,
            PinId::OutParam => 35,
            PinId::SemiOutParam => 36,
            PinId::Propext => 37,
            PinId::ClassicalChoice => 38,
            PinId::NatRec => 39,
            PinId::EqRefl => 40,
            PinId::EqRec => 41,
            PinId::False => 42,
            PinId::FalseRec => 43,
            PinId::Empty => 44,
            PinId::EmptyRec => 45,
            PinId::Iff => 46,
            PinId::IffIntro => 47,
            PinId::IffRec => 48,
            PinId::Nonempty => 49,
            PinId::NonemptyIntro => 50,
            PinId::NonemptyRec => 51,
        }
    }

    /// Pin at index `idx` in [`PINNED_DIGESTS`], if in range.
    pub const fn from_index(idx: usize) -> Option<Self> {
        match idx {
            0 => Some(PinId::Nat),
            1 => Some(PinId::NatZero),
            2 => Some(PinId::NatSucc),
            3 => Some(PinId::BoolTrue),
            4 => Some(PinId::BoolFalse),
            5 => Some(PinId::String),
            6 => Some(PinId::StringOfList),
            7 => Some(PinId::Char),
            8 => Some(PinId::CharOfNat),
            9 => Some(PinId::List),
            10 => Some(PinId::ListNil),
            11 => Some(PinId::ListCons),
            12 => Some(PinId::Eq),
            13 => Some(PinId::EagerReduce),
            14 => Some(PinId::NatAdd),
            15 => Some(PinId::NatBle),
            16 => Some(PinId::NatBeq),
            17 => Some(PinId::NatSub),
            18 => Some(PinId::NatMul),
            19 => Some(PinId::NatDiv),
            20 => Some(PinId::NatMod),
            21 => Some(PinId::NatGcd),
            22 => Some(PinId::NatPow),
            23 => Some(PinId::NatLand),
            24 => Some(PinId::NatLor),
            25 => Some(PinId::NatXor),
            26 => Some(PinId::NatShiftLeft),
            27 => Some(PinId::NatShiftRight),
            28 => Some(PinId::Quot),
            29 => Some(PinId::QuotMk),
            30 => Some(PinId::QuotLift),
            31 => Some(PinId::QuotInd),
            32 => Some(PinId::QuotSound),
            33 => Some(PinId::OptParam),
            34 => Some(PinId::AutoParam),
            35 => Some(PinId::OutParam),
            36 => Some(PinId::SemiOutParam),
            37 => Some(PinId::Propext),
            38 => Some(PinId::ClassicalChoice),
            39 => Some(PinId::NatRec),
            40 => Some(PinId::EqRefl),
            41 => Some(PinId::EqRec),
            42 => Some(PinId::False),
            43 => Some(PinId::FalseRec),
            44 => Some(PinId::Empty),
            45 => Some(PinId::EmptyRec),
            46 => Some(PinId::Iff),
            47 => Some(PinId::IffIntro),
            48 => Some(PinId::IffRec),
            49 => Some(PinId::Nonempty),
            50 => Some(PinId::NonemptyIntro),
            51 => Some(PinId::NonemptyRec),
            _ => None,
        }
    }

    /// Canonical Lean declaration spelling for this pin.
    pub const fn spelling(self) -> &'static str {
        match self {
            PinId::Nat => "Nat",
            PinId::NatZero => "Nat.zero",
            PinId::NatSucc => "Nat.succ",
            PinId::BoolTrue => "Bool.true",
            PinId::BoolFalse => "Bool.false",
            PinId::String => "String",
            PinId::StringOfList => "String.ofList",
            PinId::Char => "Char",
            PinId::CharOfNat => "Char.ofNat",
            PinId::List => "List",
            PinId::ListNil => "List.nil",
            PinId::ListCons => "List.cons",
            PinId::Eq => "Eq",
            PinId::EagerReduce => "eagerReduce",
            PinId::NatAdd => "Nat.add",
            PinId::NatBle => "Nat.ble",
            PinId::NatBeq => "Nat.beq",
            PinId::NatSub => "Nat.sub",
            PinId::NatMul => "Nat.mul",
            PinId::NatDiv => "Nat.div",
            PinId::NatMod => "Nat.mod",
            PinId::NatGcd => "Nat.gcd",
            PinId::NatPow => "Nat.pow",
            PinId::NatLand => "Nat.land",
            PinId::NatLor => "Nat.lor",
            PinId::NatXor => "Nat.xor",
            PinId::NatShiftLeft => "Nat.shiftLeft",
            PinId::NatShiftRight => "Nat.shiftRight",
            PinId::Quot => "Quot",
            PinId::QuotMk => "Quot.mk",
            PinId::QuotLift => "Quot.lift",
            PinId::QuotInd => "Quot.ind",
            PinId::QuotSound => "Quot.sound",
            PinId::OptParam => "optParam",
            PinId::AutoParam => "autoParam",
            PinId::OutParam => "outParam",
            PinId::SemiOutParam => "semiOutParam",
            PinId::Propext => "propext",
            PinId::ClassicalChoice => "Classical.choice",
            PinId::NatRec => "Nat.rec",
            PinId::EqRefl => "Eq.refl",
            PinId::EqRec => "Eq.rec",
            PinId::False => "False",
            PinId::FalseRec => "False.rec",
            PinId::Empty => "Empty",
            PinId::EmptyRec => "Empty.rec",
            PinId::Iff => "Iff",
            PinId::IffIntro => "Iff.intro",
            PinId::IffRec => "Iff.rec",
            PinId::Nonempty => "Nonempty",
            PinId::NonemptyIntro => "Nonempty.intro",
            PinId::NonemptyRec => "Nonempty.rec",
        }
    }

    /// Pinned Lean 4.36.0 address digest for this pin.
    pub const fn address(self) -> Digest {
        PINNED_DIGESTS[self.index()]
    }

    /// Canonical Lean 4.36.0 `info` digest (`INFO_QUOT(u, ty)`) for the four quotient primitives,
    /// verifying both universe arity and full quotient type beyond `ADDR_QUOT(kind, eq)`.
    pub const fn quot_info(self) -> Option<Digest> {
        match self {
            PinId::Quot => Some([
                0x3baec2a9, 0x271f30c3, 0x4b3940ac, 0x05259626, 0x0c6697ea, 0x5770a00f, 0x5302a762,
                0x11047152,
            ]),
            PinId::QuotMk => Some([
                0x06313e9c, 0x757c1d71, 0x6415bb5d, 0x3a5c80a9, 0x1c55758f, 0x4b7763fc, 0x492363e4,
                0x4c7b676d,
            ]),
            PinId::QuotLift => Some([
                0x52d5c9d6, 0x1c59e8e1, 0x40359026, 0x0f8baec1, 0x25b98972, 0x255b3f73, 0x6547c4e7,
                0x3deda764,
            ]),
            PinId::QuotInd => Some([
                0x01f300da, 0x05a18f1b, 0x2c9d688a, 0x0411c2f2, 0x7146e560, 0x33a461d1, 0x1e3edb69,
                0x5ed584f0,
            ]),
            _ => None,
        }
    }
}

/// Look up whether a 1- or 2-component structural name matches a canonical pinned entry.
pub fn match_pinned_two_part(first: &str, second: Option<&str>) -> Option<(PinId, Digest)> {
    let pin = match second {
        None => match first {
            "Nat" => Some(PinId::Nat),
            "String" => Some(PinId::String),
            "Char" => Some(PinId::Char),
            "List" => Some(PinId::List),
            "Eq" => Some(PinId::Eq),
            "eagerReduce" => Some(PinId::EagerReduce),
            "Quot" => Some(PinId::Quot),
            "optParam" => Some(PinId::OptParam),
            "autoParam" => Some(PinId::AutoParam),
            "outParam" => Some(PinId::OutParam),
            "semiOutParam" => Some(PinId::SemiOutParam),
            "propext" => Some(PinId::Propext),
            "False" => Some(PinId::False),
            "Empty" => Some(PinId::Empty),
            "Iff" => Some(PinId::Iff),
            "Nonempty" => Some(PinId::Nonempty),
            _ => None,
        },
        Some(s) => match first {
            "Nat" => match s {
                "zero" => Some(PinId::NatZero),
                "succ" => Some(PinId::NatSucc),
                "add" => Some(PinId::NatAdd),
                "ble" => Some(PinId::NatBle),
                "beq" => Some(PinId::NatBeq),
                "sub" => Some(PinId::NatSub),
                "mul" => Some(PinId::NatMul),
                "div" => Some(PinId::NatDiv),
                "mod" => Some(PinId::NatMod),
                "gcd" => Some(PinId::NatGcd),
                "pow" => Some(PinId::NatPow),
                "land" => Some(PinId::NatLand),
                "lor" => Some(PinId::NatLor),
                "xor" => Some(PinId::NatXor),
                "shiftLeft" => Some(PinId::NatShiftLeft),
                "shiftRight" => Some(PinId::NatShiftRight),
                "rec" => Some(PinId::NatRec),
                _ => None,
            },
            "Bool" => match s {
                "true" => Some(PinId::BoolTrue),
                "false" => Some(PinId::BoolFalse),
                _ => None,
            },
            "String" => match s {
                "ofList" => Some(PinId::StringOfList),
                _ => None,
            },
            "Char" => match s {
                "ofNat" => Some(PinId::CharOfNat),
                _ => None,
            },
            "List" => match s {
                "nil" => Some(PinId::ListNil),
                "cons" => Some(PinId::ListCons),
                _ => None,
            },
            "Quot" => match s {
                "mk" => Some(PinId::QuotMk),
                "lift" => Some(PinId::QuotLift),
                "ind" => Some(PinId::QuotInd),
                "sound" => Some(PinId::QuotSound),
                _ => None,
            },
            "Classical" => match s {
                "choice" => Some(PinId::ClassicalChoice),
                _ => None,
            },
            "Eq" => match s {
                "refl" => Some(PinId::EqRefl),
                "rec" => Some(PinId::EqRec),
                _ => None,
            },
            "False" => match s {
                "rec" => Some(PinId::FalseRec),
                _ => None,
            },
            "Empty" => match s {
                "rec" => Some(PinId::EmptyRec),
                _ => None,
            },
            "Iff" => match s {
                "intro" => Some(PinId::IffIntro),
                "rec" => Some(PinId::IffRec),
                _ => None,
            },
            "Nonempty" => match s {
                "intro" => Some(PinId::NonemptyIntro),
                "rec" => Some(PinId::NonemptyRec),
                _ => None,
            },
            _ => None,
        },
    }?;
    Some((pin, pin.address()))
}

/// Whether a 1- or 2-component structural name is in `Encoder.reservedTarget`
/// (`reservedBasisNames ∪ arithmeticPins ∪ interfacePins ∪ annotationPins`).
pub fn is_reserved_target(first: &str, second: Option<&str>) -> bool {
    match second {
        None => matches!(
            first,
            "Eq" | "Nat"
                | "Empty"
                | "False"
                | "Quot"
                | "String"
                | "Char"
                | "outParam"
                | "optParam"
                | "semiOutParam"
                | "autoParam"
                | "eagerReduce"
        ),
        Some(s) => match first {
            "Eq" => matches!(s, "refl" | "rec"),
            "Nat" => matches!(
                s,
                "zero"
                    | "succ"
                    | "rec"
                    | "add"
                    | "ble"
                    | "beq"
                    | "sub"
                    | "mul"
                    | "div"
                    | "mod"
                    | "gcd"
                    | "pow"
                    | "land"
                    | "lor"
                    | "xor"
                    | "shiftLeft"
                    | "shiftRight"
            ),
            "Empty" | "False" => s == "rec",
            "Quot" => matches!(s, "mk" | "lift" | "ind" | "sound"),
            "Bool" => matches!(s, "true" | "false"),
            "String" => s == "ofList",
            "Char" => s == "ofNat",
            "List" => matches!(s, "nil" | "cons"),
            _ => false,
        },
    }
}

/// Whether a 1- or 2-component structural name is a pin checked by `Encoder.checkPins` or `basisNamesOk`.
pub fn is_checked_pin(first: &str, second: Option<&str>) -> bool {
    is_reserved_target(first, second) || (first == "List" && second.is_none())
}

/// If a 1- or 2-component structural name is one of the 3 standard axioms, return its `(pin, bit)`.
pub fn standard_axiom_bit(first: &str, second: Option<&str>) -> Option<(PinId, u8)> {
    match second {
        None => {
            if first == "propext" {
                Some((PinId::Propext, AXIOM_PROPEXT))
            } else {
                None
            }
        }
        Some(s) => {
            if first == "Classical" && s == "choice" {
                Some((PinId::ClassicalChoice, AXIOM_CLASSICAL_CHOICE))
            } else if first == "Quot" && s == "sound" {
                Some((PinId::QuotSound, AXIOM_QUOT_SOUND))
            } else {
                None
            }
        }
    }
}
