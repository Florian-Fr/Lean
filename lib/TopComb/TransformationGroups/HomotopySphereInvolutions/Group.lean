module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.InverseSum
public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumAssociativity
public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumLEquivalence

/-!
# The groups of involutions of homotopy spheres

Bredon, *Introduction to Compact Transformation Groups*, Section VI.8 (p. 340): the set `Θ_kⁿ` of
`L`-equivalence classes of smooth involutions of homotopy spheres, with oriented fixed set of
dimension `k`, is an abelian group under connected sum, for `n ≥ 5` and `0 < k < n`.

* `TopComb.HomotopySphereInvolution.IsConnectedSum.lEquivalent`: connected sums respect
  `L`-equivalence;
* `TopComb.HomotopySphereInvolution.Theta n k`: the set of classes, and
  `TopComb.HomotopySphereInvolution.Theta.addCommGroup` its structure;
* `TopComb.HomotopySphereInvolution.Theta.mk_eq_add`: the sum is the class of each connected sum;
* `TopComb.HomotopySphereInvolution.Theta.mk_eq_zero_iff_exists_involution`: the classes that are
  zero;
* `TopComb.HomotopySphereInvolution.Theta.nsmul_mk_eq_zero_iff`: multiples of a class.
-/

@[expose] public section

noncomputable section

open Set Module

open scoped Manifold ContDiff

namespace TopComb.HomotopySphereInvolution

variable {n k : ℕ} {A B C A' B' C' : HomotopySphereInvolution n k}

/-! ### Properties of the objects -/

theorem simplyConnectedSpace (hn : 2 ≤ n) (A : HomotopySphereInvolution n k) :
    SimplyConnectedSpace A.Carrier := by
  obtain ⟨e⟩ := A.nonempty_homotopyEquiv
  have : SimplyConnectedSpace (USph n) :=
    TauCeti.simplyConnectedSpace_sphere
      (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast by lia) 0 zero_le_one
  exact e.simplyConnectedSpace

theorem LEquivalent.refl (A : HomotopySphereInvolution n k) : A.LEquivalent A :=
  SmoothInvolution.LEquivalent.refl _

theorem LEquivalent.symm (h : A.LEquivalent B) : B.LEquivalent A :=
  SmoothInvolution.LEquivalent.symm h

theorem LEquivalent.trans (h : A.LEquivalent B) (h' : B.LEquivalent C) : A.LEquivalent C :=
  SmoothInvolution.LEquivalent.trans h h'

/-- Each object has an invariant chart. -/
theorem exists_isPositiveChart (hk : k < n) (A : HomotopySphereInvolution n k) :
    ∃ φ, A.involution.IsPositiveChart φ :=
  let ⟨_, hx⟩ := A.involution.exists_apply_eq
  let ⟨φ, hφ, _⟩ := SmoothInvolution.exists_isPositiveChart hk A.involution hx
  ⟨φ, hφ⟩

/-- **Connected sums exist** (Bredon, *Introduction to Compact Transformation Groups*, p. 340). -/
theorem exists_isConnectedSum (h5 : 5 ≤ n) (hk0 : k ≠ 0) (hk : k < n)
    (A B : HomotopySphereInvolution n k) : ∃ C, A.IsConnectedSum B C := by
  obtain ⟨φ, hφ⟩ := A.exists_isPositiveChart hk
  obtain ⟨ψ, hψ⟩ := B.exists_isPositiveChart hk
  obtain ⟨C, j₁, j₂, h⟩ := exists_isSumAlong h5 hk0 hk.le A B hφ hψ
  exact ⟨C, h.isConnectedSum⟩

theorem IsConnectedSum.symm (h : A.IsConnectedSum B C) : B.IsConnectedSum A C :=
  SmoothInvolution.IsConnectedSum.symm h

/-- **Connected sums are unique** up to equivalence. -/
theorem IsConnectedSum.equivalent (hk0 : k ≠ 0) (hk : k < n) (h : A.IsConnectedSum B C)
    (h' : A.IsConnectedSum B C') : C.involution.Equivalent C'.involution := by
  obtain ⟨_, _, _, _, h⟩ := SmoothInvolution.isConnectedSum_iff.1 h
  obtain ⟨_, _, _, _, h'⟩ := SmoothInvolution.isConnectedSum_iff.1 h'
  have := A.preconnectedSpace (by omega)
  have := B.preconnectedSpace (by omega)
  exact h.equivalent hk0 hk.le (A.isPreconnected_fixed hk0 hk) (B.isPreconnected_fixed hk0 hk) h'

/-! ### Sums and `L`-equivalence -/

/-- Sums with a fixed object respect `L`-equivalence. -/
theorem IsConnectedSum.lEquivalent_left (h5 : 5 ≤ n) (hk0 : k ≠ 0) (hk : k < n)
    (h : A.IsConnectedSum B C) (h' : A'.IsConnectedSum B C') (hA : A.LEquivalent A') :
    C.LEquivalent C' := by
  obtain ⟨A₁, A₁', ⟨g, hg⟩, ⟨g', hg'⟩, ⟨K⟩⟩ := SmoothInvolution.LEquivalent.cylEquivalent hA
  obtain ⟨D, φ₀, φ₁, a, b, c, hD⟩ := K.exists_isNormalTube A.isModCohomologySphere hk0 hk
  obtain ⟨ψ, hψ⟩ := B.exists_isPositiveChart hk
  let X : HomotopySphereInvolution n k := { A with involution := A₁ }
  let X' : HomotopySphereInvolution n k := { A with involution := A₁' }
  obtain ⟨S, j₁, j₂, hS⟩ := exists_isSumAlong h5 hk0 hk.le X B hD.chart₀ hψ
  obtain ⟨S', j₁', j₂', hS'⟩ := exists_isSumAlong h5 hk0 hk.le X' B hD.chart₁ hψ
  have := A.simplyConnectedSpace (by omega)
  have := S.simplyConnectedSpace (by omega)
  have := S'.simplyConnectedSpace (by omega)
  have key : S.LEquivalent S' := hD.lEquivalent h5 hk0 B.nonempty_homotopyEquiv hS hS'
  obtain ⟨_, _, _, _, h⟩ := SmoothInvolution.isConnectedSum_iff.1 h
  obtain ⟨_, _, _, _, h'⟩ := SmoothInvolution.isConnectedSum_iff.1 h'
  have h1 : X.IsConnectedSum B C := (h.congr_left hg).isConnectedSum
  have h2 : X'.IsConnectedSum B C' := (h'.congr_left hg').isConnectedSum
  exact ((h1.equivalent hk0 hk hS.isConnectedSum).lEquivalent.trans key).trans
    (IsConnectedSum.equivalent (A := X') hk0 hk hS'.isConnectedSum h2).lEquivalent

/-- **Connected sums respect `L`-equivalence** (Bredon, *Introduction to Compact Transformation
Groups*, pp. 338, 340), for `n ≥ 5` and `0 < k < n`. -/
theorem IsConnectedSum.lEquivalent (h5 : 5 ≤ n) (hk0 : k ≠ 0) (hk : k < n)
    (h : A.IsConnectedSum B C) (h' : A'.IsConnectedSum B' C') (hA : A.LEquivalent A')
    (hB : B.LEquivalent B') : C.LEquivalent C' := by
  obtain ⟨S, hS⟩ := exists_isConnectedSum h5 hk0 hk A' B
  exact (h.lEquivalent_left h5 hk0 hk hS hA).trans
    (hS.symm.lEquivalent_left h5 hk0 hk h'.symm hB)

/-- **Associativity**: a sum of `A # B` and `D` is `L`-equivalent to a sum of `A` and `B # D`. -/
theorem IsConnectedSum.assoc {D E F : HomotopySphereInvolution n k} (h5 : 5 ≤ n) (hk0 : k ≠ 0)
    (hk : k < n) (h₁ : A.IsConnectedSum B C) (h₂ : C.IsConnectedSum D E)
    (h₃ : B.IsConnectedSum D C') (h₄ : A.IsConnectedSum C' F) : E.LEquivalent F := by
  obtain ⟨φ, hφ⟩ := A.exists_isPositiveChart hk
  obtain ⟨ψ, hψ⟩ := B.exists_isPositiveChart hk
  obtain ⟨χ, hχ⟩ := D.exists_isPositiveChart hk
  obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hd⟩ := hψ.exists_disjoint hk0 hk.le
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isSumAlong h5 hk0 hk.le A B hφ hψ₁
  obtain ⟨Y, i₁, i₂, hY⟩ := exists_isSumAlong h5 hk0 hk.le B D hψ₂ hχ
  obtain ⟨Z, l₁, l₂, hZ⟩ := exists_isSumAlong h5 hk0 hk.le X D
    (hψ₂.comp_isEmbeddingOn hX.emb₂ fun v h0 => hd 0 v (Eq.symm h0)) hχ
  obtain ⟨G, hG⟩ := hX.assoc hZ hY hd
  have h6 : C.LEquivalent X := h₁.lEquivalent h5 hk0 hk hX.isConnectedSum (.refl _) (.refl _)
  have h7 : Y.LEquivalent C' :=
    IsConnectedSum.lEquivalent h5 hk0 hk hY.isConnectedSum h₃ (.refl _) (.refl _)
  exact (h₂.lEquivalent h5 hk0 hk hZ.isConnectedSum h6 (.refl _)).trans
    (IsConnectedSum.lEquivalent h5 hk0 hk hG.isConnectedSum h₄ (.refl _) h7)

/-- The linear involution of `Sⁿ` as an involution of a homotopy sphere. -/
def linear (hk0 : k ≠ 0) (hk : k ≤ n) : HomotopySphereInvolution n k :=
  (SphereInvolution.linear hk0 hk).toHomotopySphereInvolution

/-- **The linear involution is neutral** for the connected sum. -/
theorem isConnectedSum_linear (hk0 : k ≠ 0) (hk : k < n) (A : HomotopySphereInvolution n k) :
    A.IsConnectedSum (linear hk0 hk.le) A :=
  let ⟨_, hφ⟩ := A.exists_isPositiveChart hk
  (hφ.isSumAlong_linear hk0 hk.le).isConnectedSum

/-- **The opposite object is an inverse**: the sums of `A` and `-A` are `L`-equivalent to the linear
involution of `Sⁿ`. -/
theorem IsConnectedSum.lEquivalent_linear [NeZero n] [NeZero k] (h5 : 5 ≤ n) (hk0 : k ≠ 0)
    (hk : k < n) (h : A.IsConnectedSum A.neg C) : C.LEquivalent (linear hk0 hk.le) := by
  obtain ⟨φ, hφ⟩ := A.exists_isPositiveChart hk
  obtain ⟨S, j₁, j₂, hS⟩ := exists_isSumAlong h5 hk0 hk.le A A.neg hφ
    (hφ.comp_reflectFirst hk.le)
  have := S.simplyConnectedSpace (by omega)
  exact (h.lEquivalent h5 hk0 hk hS.isConnectedSum (.refl _) (.refl _)).trans
    (hS.lEquivalent_linear h5 hk0 hk A.nonempty_homotopyEquiv (S.isPreconnected_fixed hk0 hk))

/-! ### The group -/

/-- **`L`-equivalence as a setoid.** -/
def lSetoid (n k : ℕ) : Setoid (HomotopySphereInvolution n k) :=
  ⟨LEquivalent, .refl, .symm, .trans⟩

/-- **The set `Θ_kⁿ`** of `L`-equivalence classes of smooth involutions of oriented homotopy
`n`-spheres with oriented fixed set of dimension `k` (Bredon, *Introduction to Compact
Transformation Groups*, p. 340). -/
def Theta (n k : ℕ) : Type 1 := Quotient (lSetoid n k)

/-- The `L`-equivalence class of an object. -/
def Theta.mk (A : HomotopySphereInvolution n k) : Theta n k := Quotient.mk (lSetoid n k) A

theorem Theta.mk_eq_mk : Theta.mk A = Theta.mk B ↔ A.LEquivalent B :=
  Quotient.eq (r := lSetoid n k)

theorem Theta.mk_surjective (a : Theta n k) : ∃ A, Theta.mk A = a := Quotient.exists_rep a

/-- **The abelian group `Θ_kⁿ`** (Bredon, *Introduction to Compact Transformation Groups*, p. 340),
for `n ≥ 5` and `0 < k < n`: connected sum defines the addition, the linear involution of `Sⁿ`
represents zero and the inverse is given by the reversal of both orientations. -/
@[implicit_reducible]
def Theta.addCommGroup (h5 : 5 ≤ n) (hk0 : k ≠ 0) (hk : k < n) : AddCommGroup (Theta n k) :=
  haveI : NeZero k := ⟨hk0⟩
  haveI : NeZero n := ⟨by omega⟩
  let S := fun A B : HomotopySphereInvolution n k =>
    (exists_isConnectedSum h5 hk0 hk A B).choose
  have hS : ∀ A B : HomotopySphereInvolution n k, A.IsConnectedSum B (S A B) := fun A B =>
    (exists_isConnectedSum h5 hk0 hk A B).choose_spec
  letI : Add (Theta n k) := ⟨Quotient.map₂ (sa := lSetoid n k) (sb := lSetoid n k)
    (sc := lSetoid n k) S fun _ _ h _ _ h' => (hS _ _).lEquivalent h5 hk0 hk (hS _ _) h h'⟩
  have comm : ∀ a b : Theta n k, a + b = b + a := fun a b => Quotient.inductionOn₂ a b fun _ _ =>
    Quotient.sound ((hS _ _).symm.lEquivalent h5 hk0 hk (hS _ _) (.refl _) (.refl _))
  have add_zero : ∀ a : Theta n k, a + Theta.mk (linear hk0 hk.le) = a := fun a =>
    Quotient.inductionOn a fun A => Quotient.sound
      ((hS _ _).lEquivalent h5 hk0 hk (isConnectedSum_linear hk0 hk A) (.refl _) (.refl _))
  have assoc : ∀ a b c : Theta n k, a + b + c = a + (b + c) := fun a b c =>
    Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound
      ((hS _ _).assoc h5 hk0 hk (hS _ _) (hS _ _) (hS _ _))
  have key : ∀ A : HomotopySphereInvolution n k,
      Theta.mk A + Theta.mk A.neg = Theta.mk (linear hk0 hk.le) := fun A =>
    Quotient.sound ((hS _ _).lEquivalent_linear h5 hk0 hk)
  have hneg : ∀ A B : HomotopySphereInvolution n k, A.LEquivalent B → A.neg.LEquivalent B.neg :=
    fun A B h => Theta.mk_eq_mk.1 <| by
      rw [← add_zero (Theta.mk A.neg), ← key B, ← Theta.mk_eq_mk.2 h, ← assoc,
        comm (Theta.mk A.neg), key A, comm, add_zero]
  letI : Zero (Theta n k) := ⟨Theta.mk (linear hk0 hk.le)⟩
  letI : Neg (Theta n k) := ⟨Quotient.map (sa := lSetoid n k) (sb := lSetoid n k) neg hneg⟩
  { add_assoc := assoc
    zero_add := fun a => (comm _ a).trans (add_zero a)
    add_zero := add_zero
    add_comm := comm
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun a => Quotient.inductionOn a fun A =>
      (comm (Theta.mk A.neg) (Theta.mk A)).trans (key A) }

section Classes

variable (h5 : 5 ≤ n) (hk0 : k ≠ 0) (hk : k < n)

/-- **The sum in `Θ_kⁿ` is the class of each connected sum.** -/
theorem Theta.mk_eq_add (h : A.IsConnectedSum B C) :
    letI := Theta.addCommGroup h5 hk0 hk
    Theta.mk C = Theta.mk A + Theta.mk B :=
  Quotient.sound (h.lEquivalent h5 hk0 hk (exists_isConnectedSum h5 hk0 hk A B).choose_spec
    (.refl _) (.refl _))

/-- **The inverse in `Θ_kⁿ`** is given by the reversal of both orientations. -/
theorem Theta.mk_neg [NeZero n] [NeZero k] (A : HomotopySphereInvolution n k) :
    letI := Theta.addCommGroup h5 hk0 hk
    Theta.mk A.neg = -Theta.mk A := rfl

/-- **The linear involution of `Sⁿ` represents zero in `Θ_kⁿ`.** -/
theorem Theta.mk_eq_zero_iff :
    letI := Theta.addCommGroup h5 hk0 hk
    Theta.mk A = 0 ↔ A.LEquivalent (linear hk0 hk.le) :=
  Theta.mk_eq_mk

/-- **The classes that are zero in `Θ_kⁿ`.** The class of an involution `T` of `Σ` is zero if and
only if there is a diffeomorphism `h : Σ → Sⁿ` such that `r h(x) ↦ r h(T x)`, for large `r`, extends
to a smooth involution of `ℝⁿ⁺¹`. -/
theorem Theta.mk_eq_zero_iff_exists_involution :
    letI := Theta.addCommGroup h5 hk0 hk
    Theta.mk A = 0 ↔
      ∃ (h : A.Carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) (J : Euc (n + 1) → Euc (n + 1)) (R : ℝ),
        ContDiff ℝ ∞ J ∧ Function.Involutive J ∧
        ∀ x, ∀ r > R, J (r • (h x : Euc (n + 1))) = r • (h (A.involution x) : Euc (n + 1)) :=
  haveI := A.simplyConnectedSpace (by omega)
  (Theta.mk_eq_zero_iff h5 hk0 hk).trans
    (SmoothInvolution.lEquivalent_linear_iff h5 hk0 hk (A.isPreconnected_fixed hk0 hk))

/-- **Multiples of a class in `Θ_kⁿ`.** Let `S₀ = A` and let `Sᵢ₊₁` be a connected sum of `Sᵢ` and
`A`. Then `Sₘ` represents the `(m + 1)`-fold multiple of the class of `A`. -/
theorem Theta.mk_eq_nsmul {S : ℕ → HomotopySphereInvolution n k} {m : ℕ} (h0 : S 0 = A)
    (hS : ∀ i < m, (S i).IsConnectedSum A (S (i + 1))) :
    letI := Theta.addCommGroup h5 hk0 hk
    Theta.mk (S m) = (m + 1) • Theta.mk A := by
  let _ := Theta.addCommGroup h5 hk0 hk
  induction m with
  | zero => rw [h0, zero_add, one_nsmul]
  | succ m ih =>
    rw [Theta.mk_eq_add h5 hk0 hk (hS m m.lt_succ_self), ih fun i hi => hS i (by omega),
      succ_nsmul _ (m + 1)]

/-- **Multiples that are zero.** If `Sₘ` is the connected sum of `m + 1` copies of `A`, then the
`(m + 1)`-fold multiple of the class of `A` is zero in `Θ_kⁿ` if and only if `Sₘ` is `L`-equivalent
to the linear involution of `Sⁿ`. -/
theorem Theta.nsmul_mk_eq_zero_iff {S : ℕ → HomotopySphereInvolution n k} {m : ℕ} (h0 : S 0 = A)
    (hS : ∀ i < m, (S i).IsConnectedSum A (S (i + 1))) :
    letI := Theta.addCommGroup h5 hk0 hk
    (m + 1) • Theta.mk A = 0 ↔ (S m).LEquivalent (linear hk0 hk.le) := by
  rw [← Theta.mk_eq_nsmul h5 hk0 hk h0 hS]
  exact Theta.mk_eq_zero_iff h5 hk0 hk

end Classes

end TopComb.HomotopySphereInvolution
