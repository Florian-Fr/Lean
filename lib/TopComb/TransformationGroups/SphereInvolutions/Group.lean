module

public import TopComb.TransformationGroups.SphereInvolutions.GluedSum
public import TopComb.TransformationGroups.SphereInvolutions.Inverse
public import TopComb.TransformationGroups.SphereInvolutions.TubeInsertion

/-!
# The groups of involutions of spheres

Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.8.2 (p. 339).

* `TopComb.SphereInvolution.IsConnectedSum.equivalent`: the connected sum is well defined up to `≈`;
* `TopComb.SphereInvolution.EquivClass n k` is the set of classes for `≈`, and
  `TopComb.SphereInvolution.EquivClass.addCommMonoid` its structure under connected sum;
* `TopComb.SphereInvolution.Phi n k` is the set of `L`-equivalence classes, and
  `TopComb.SphereInvolution.Phi.addCommGroup` its structure under connected sum.
-/

@[expose] public section

noncomputable section

namespace TopComb.SphereInvolution

variable {n k : ℕ} {A B C A' B' C' : SphereInvolution n k}

/-- **The connected sum is well defined** up to equivalence (Bredon, *Introduction to Compact
Transformation Groups*, p. 338): it depends neither on the invariant charts nor on the choice of
the objects in their classes. -/
theorem IsConnectedSum.equivalent (hk0 : k ≠ 0) (hk : k < n) (h : IsConnectedSum A B C)
    (h' : IsConnectedSum A' B' C') (hA : A.Equivalent A') (hB : B.Equivalent B') :
    C.Equivalent C' :=
  (isSum_of_isConnectedSum (hk0 := hk0) (hk := hk.le) hk h).equivalent hk
    (isSum_of_isConnectedSum hk h') hA hB

/-- **The addition of classes** given by the relation `IsSum`, for an equivalence relation that is
compatible with it. -/
@[implicit_reducible]
def addCommMonoidQuotient (hk0 : k ≠ 0) (hk : k < n) (r : Setoid (SphereInvolution n k))
    (hr : ∀ {A B C A' B' C' : SphereInvolution n k}, IsSum hk0 hk.le A B C →
      IsSum hk0 hk.le A' B' C' → r A A' → r B B' → r C C') : AddCommMonoid (Quotient r) :=
  let S := fun A B => (exists_isSum hk0 hk.le hk A B).choose
  have hS : ∀ A B, IsSum hk0 hk.le A B (S A B) := fun A B =>
    (exists_isSum hk0 hk.le hk A B).choose_spec
  let add : Quotient r → Quotient r → Quotient r :=
    Quotient.map₂ S fun _ _ h _ _ h' => hr (hS _ _) (hS _ _) h h'
  have comm : ∀ a b, add a b = add b a := fun a b => Quotient.inductionOn₂ a b fun _ _ =>
    Quotient.sound (hr (hS _ _) ((hS _ _).comm hk) (r.refl _) (r.refl _))
  have right_comm : ∀ a b c, add (add a b) c = add (add a c) b := fun a b c =>
    Quotient.inductionOn₃ a b c fun A B C => Quotient.sound
      (hr (hS _ C) ((hS A C).right_comm hk (hS _ B) (hS A B)) (r.refl _) (r.refl _))
  have add_zero : ∀ a, add a ⟦linear hk0 hk.le⟧ = a := fun a => Quotient.inductionOn a fun A =>
    Quotient.sound (hr (hS _ _) (isSum_linear hk0 hk.le hk A) (r.refl _) (r.refl _))
  letI : Add (Quotient r) := ⟨add⟩
  letI : Zero (Quotient r) := ⟨⟦linear hk0 hk.le⟧⟩
  { add_assoc := fun a b c => by
      change add (add a b) c = add a (add b c)
      rw [comm a (add b c), right_comm b c a, comm b a]
    zero_add := fun a => (comm _ a).trans (add_zero a)
    add_zero := add_zero
    add_comm := comm
    nsmul := nsmulRec }

theorem mk_eq_add_of_isSum (hk0 : k ≠ 0) (hk : k < n) (r : Setoid (SphereInvolution n k))
    (hr : ∀ {A B C A' B' C' : SphereInvolution n k}, IsSum hk0 hk.le A B C →
      IsSum hk0 hk.le A' B' C' → r A A' → r B B' → r C C') (h : IsSum hk0 hk.le A B C) :
    letI := addCommMonoidQuotient hk0 hk r hr
    (⟦C⟧ : Quotient r) = ⟦A⟧ + ⟦B⟧ :=
  Quotient.sound (hr h (exists_isSum hk0 hk.le hk A B).choose_spec (r.refl _) (r.refl _))

/-- The relation `≈` as a setoid. -/
def equivSetoid (n k : ℕ) : Setoid (SphereInvolution n k) :=
  ⟨Equivalent, .refl, .symm, .trans⟩

/-- **`L`-equivalence as a setoid.** -/
def lSetoid (n k : ℕ) : Setoid (SphereInvolution n k) :=
  ⟨LEquivalent, .refl, .symm, .trans⟩

/-- **The set of classes for `≈`** of smooth involutions of `Sⁿ` with oriented fixed set of
dimension `k`. -/
def EquivClass (n k : ℕ) : Type := Quotient (equivSetoid n k)

/-- **The set `Φₖⁿ`** of `L`-equivalence classes of smooth involutions of the oriented sphere `Sⁿ`
with oriented fixed set of dimension `k` (Bredon, *Introduction to Compact Transformation Groups*,
p. 339). -/
def Phi (n k : ℕ) : Type := Quotient (lSetoid n k)

/-- The class of an object for `≈`. -/
def EquivClass.mk (A : SphereInvolution n k) : EquivClass n k := Quotient.mk (equivSetoid n k) A

/-- The `L`-equivalence class of an object. -/
def Phi.mk (A : SphereInvolution n k) : Phi n k := Quotient.mk (lSetoid n k) A

theorem EquivClass.mk_eq_mk : EquivClass.mk A = EquivClass.mk B ↔ A.Equivalent B :=
  Quotient.eq (r := equivSetoid n k)

theorem Phi.mk_eq_mk : Phi.mk A = Phi.mk B ↔ A.LEquivalent B := Quotient.eq (r := lSetoid n k)

theorem EquivClass.mk_surjective (a : EquivClass n k) : ∃ A, EquivClass.mk A = a :=
  Quotient.exists_rep a

theorem Phi.mk_surjective (a : Phi n k) : ∃ A, Phi.mk A = a := Quotient.exists_rep a

/-- **The abelian semigroup of involutions up to `≈`** under connected sum (Bredon, *Introduction to
Compact Transformation Groups*, p. 337). The linear involution represents zero. -/
@[implicit_reducible]
def EquivClass.addCommMonoid (hk0 : k ≠ 0) (hk : k < n) : AddCommMonoid (EquivClass n k) :=
  addCommMonoidQuotient hk0 hk (equivSetoid n k) (IsSum.equivalent hk)

theorem EquivClass.mk_eq_add (hk0 : k ≠ 0) (hk : k < n) (h : IsConnectedSum A B C) :
    letI := EquivClass.addCommMonoid hk0 hk
    EquivClass.mk C = EquivClass.mk A + EquivClass.mk B :=
  mk_eq_add_of_isSum hk0 hk (equivSetoid n k) (IsSum.equivalent hk) (isSum_of_isConnectedSum hk h)

/-- **The abelian group `Φₖⁿ`** (Bredon, *Introduction to Compact Transformation Groups*, Theorem
VI.8.2, p. 339): connected sum defines the addition, the linear involution represents zero and the
inverse is given by the reversal of both orientations. -/
@[implicit_reducible]
def Phi.addCommGroup (hk0 : k ≠ 0) (hk : k < n) : AddCommGroup (Phi n k) :=
  haveI : NeZero k := ⟨hk0⟩
  haveI : NeZero n := ⟨(hk.trans_le' (Nat.zero_le k)).ne'⟩
  letI M : AddCommMonoid (Phi n k) :=
    addCommMonoidQuotient hk0 hk (lSetoid n k) (IsSum.lEquivalent hk)
  have key : ∀ A : SphereInvolution n k, Phi.mk A + Phi.mk A.neg = 0 := fun A => by
    obtain ⟨C, hC⟩ := exists_isSum hk0 hk.le hk A A.neg
    exact (mk_eq_add_of_isSum hk0 hk (lSetoid n k) (IsSum.lEquivalent hk) hC).symm.trans
      (Phi.mk_eq_mk.2 (hC.lEquivalent_linear_of_neg hk))
  have hneg : ∀ A B : SphereInvolution n k, A.LEquivalent B → A.neg.LEquivalent B.neg :=
    fun A B h => Phi.mk_eq_mk.1 <| by
      rw [← add_zero (Phi.mk A.neg), ← key B, ← Phi.mk_eq_mk.2 h, ← add_assoc,
        add_comm (Phi.mk A.neg), key A, zero_add]
  letI : Neg (Phi n k) := ⟨Quotient.map (sa := lSetoid n k) (sb := lSetoid n k) neg hneg⟩
  { M with
    zsmul := zsmulRec
    neg_add_cancel := fun a => Quotient.inductionOn a fun A =>
      (add_comm (Phi.mk A.neg) (Phi.mk A)).trans (key A) }

/-- **The sum in `Φₖⁿ` is the class of each connected sum.** -/
theorem Phi.mk_eq_add (hk0 : k ≠ 0) (hk : k < n) (h : IsConnectedSum A B C) :
    letI := Phi.addCommGroup hk0 hk
    Phi.mk C = Phi.mk A + Phi.mk B :=
  mk_eq_add_of_isSum hk0 hk (lSetoid n k) (IsSum.lEquivalent hk) (isSum_of_isConnectedSum hk h)

/-- **The inverse in `Φₖⁿ`** is given by the reversal of both orientations. -/
theorem Phi.mk_neg [NeZero n] [NeZero k] (hk0 : k ≠ 0) (hk : k < n) (A : SphereInvolution n k) :
    letI := Phi.addCommGroup hk0 hk
    Phi.mk A.neg = -Phi.mk A := rfl

/-- **The objects that represent zero in `Φₖⁿ`** are those that are equivalent to the restriction of
a smooth involution of the disc. -/
theorem Phi.mk_eq_zero_iff (hk0 : k ≠ 0) (hk : k < n) :
    letI := Phi.addCommGroup hk0 hk
    Phi.mk A = 0 ↔ ∃ B, A.Equivalent B ∧ B.ExtendsOverDisc :=
  Phi.mk_eq_mk.trans (lEquivalent_linear_iff hk0 hk)

end TopComb.SphereInvolution
