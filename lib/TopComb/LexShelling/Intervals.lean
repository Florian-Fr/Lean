module

public import TopComb.LexShelling.RootedShelling
public import TopComb.Shelling.PosetLabeling
public import TopComb.Arrangement.Poincare.HyperplaneLattice

/-!
# Rooted intervals of posets with CL-labelings

Let `κ` be a CL-labeling of a poset `Q` with roots from `s`, and let `r` be a maximal chain from `s`
to `x`. The labels of the steps above `r` give a CL-labeling of every interval `[x, z]`, and more
generally of every poset `P` with an order embedding into `Q` whose image is order connected and
which has a least element that is mapped to `x`.

## Main results

* `mapChain φ`: the image of a chain under an order embedding.
* `IsCLLabeling.pullback`: the CL-labeling of `P`.
* `IsCLLabeling.isNonpureShellable_Ioo`, `IsCLLabeling.nonempty_homotopyEquiv_sphereWedge_Ioo`,
  `IsCLLabeling.finrank_reducedCellCohomology_Ioo`: **the open interval `(x, z)`** is shellable, and
  its homotopy type and its Betti numbers are given by the falling chains from `x` to `z` with
  root `r`. They do not depend on the root, but the falling chains do.
* `IsCLLabeling.mu_eq_finsum`: `μ x z` is the sum of `(-1) ^ |c|` over these chains, for all
  `x ≤ z`.

## References

* A. Björner, M. L. Wachs, *On lexicographically shellable posets*, Trans. Amer. Math. Soc. 277
  (1983), 323–341.
* A. Björner, M. L. Wachs, *Shellable nonpure complexes and posets. I*, Trans. Amer. Math. Soc. 348
  (1996), 1299–1327.
-/

@[expose] public section

open CategoryTheory SSet TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe w' w u' u

namespace TopComb.LexShelling

open AcyclicCat ArrowChain

/-! ### Chains and order embeddings -/

section Map

variable {P : Type u'} {Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- The image of a chain under an order embedding. -/
def mapChain (φ : P ↪o Q) : {x z : P} → ArrowChain x z → ArrowChain (φ x) (φ z)
  | _, _, .nil x => .nil (φ x)
  | _, _, .cons f hf c =>
    .cons (homOfLE (φ.monotone (leOfHom f))) (φ.injective.ne hf) (mapChain φ c)

variable (φ : P ↪o Q) {x y z : P}

@[simp] theorem mapChain_nil : mapChain φ (.nil x) = .nil (φ x) := rfl

@[simp] theorem mapChain_append (c : ArrowChain x y) (d : ArrowChain y z) :
    mapChain φ (c ++ d) = mapChain φ c ++ mapChain φ d := by
  induction c with
  | nil => rfl
  | cons f hf c ih => exact congrArg (cons _ _) (ih d)

@[simp] theorem length_mapChain (c : ArrowChain x z) : (mapChain φ c).length = c.length := by
  induction c with
  | nil => rfl
  | cons f hf c ih => exact congrArg (· + 1) ih

variable {φ}

theorem mapChain_injective : Function.Injective (mapChain φ : ArrowChain x z → _) := by
  intro c d h
  induction c with
  | nil => exact d.eq_nil.symm
  | @cons x y z f hf c ih =>
    cases d with
    | nil => exact absurd (congrArg length h) (by simp [mapChain])
    | @cons _ y' _ g hg d =>
      obtain ⟨hy, hh⟩ := cons.inj h
      obtain rfl := φ.injective hy
      obtain rfl : f = g := Subsingleton.elim _ _
      rw [ih (eq_of_heq hh.2)]

/-- If the image of the embedding is order connected, it preserves saturated chains. -/
theorem isSaturated_mapChain (hφ : (Set.range φ).OrdConnected) (c : ArrowChain x z) :
    (mapChain φ c).IsSaturated ↔ c.IsSaturated := by
  induction c with
  | nil => exact Iff.rfl
  | cons f hf c ih =>
    refine and_congr ?_ ih
    rw [indecomposable_iff_covBy, indecomposable_iff_covBy, hφ.apply_covBy_apply_iff φ]

/-- If the image of the embedding is order connected, every chain between elements of the image is
the image of a chain. -/
theorem mapChain_surjective (hφ : (Set.range φ).OrdConnected) :
    Function.Surjective (mapChain φ : ArrowChain x z → _) := by
  have key : ∀ {u v : Q} (d : ArrowChain u v) {x z : P} (hx : u = φ x) (hz : v = φ z),
      ∃ c : ArrowChain x z, HEq (mapChain φ c) d := by
    intro u v d
    induction d with
    | nil u =>
      intro x z hx hz
      obtain rfl := φ.injective (hx.symm.trans hz)
      subst hx
      exact ⟨.nil _, HEq.rfl⟩
    | @cons u w v f hf d ih =>
      intro x z hx hz
      subst hx hz
      obtain ⟨y, rfl⟩ := hφ.out ⟨x, rfl⟩ ⟨z, rfl⟩ ⟨leOfHom f, d.le⟩
      obtain ⟨c, hc⟩ := ih rfl rfl
      obtain rfl := eq_of_heq hc
      exact ⟨.cons (homOfLE (φ.le_iff_le.mp (leOfHom f))) (fun h => hf (congrArg φ h)) c, HEq.rfl⟩
  intro d
  obtain ⟨c, hc⟩ := key d rfl rfl
  exact ⟨c, eq_of_heq hc⟩

/-- The saturated chains between two elements of the image. -/
noncomputable def mapSaturatedChain (hφ : (Set.range φ).OrdConnected) (x z : P) :
    SaturatedChain x z ≃ SaturatedChain (φ x) (φ z) :=
  .ofBijective (fun c => ⟨mapChain φ c.1, (isSaturated_mapChain hφ c.1).mpr c.2⟩)
    ⟨fun _ _ h => Subtype.ext (mapChain_injective (congrArg Subtype.val h)), fun d => by
      obtain ⟨c, hc⟩ := mapChain_surjective hφ d.1
      exact ⟨⟨c, (isSaturated_mapChain hφ c).mp (hc ▸ d.2)⟩, Subtype.ext hc⟩⟩

end Map

/-! ### Labelings -/

section Pullback

variable {P : Type u'} {Q : Type u} [PartialOrder P] [PartialOrder Q] {Λ : Type w} {s : Q} {s' : P}

/-- The rooted labeling of `P` that a rooted labeling of `Q` and a root `r₀` of the image of the
least element of `P` give. -/
def pullbackLabeling (κ : RootedLabeling s Λ) (φ : P ↪o Q) (r₀ : ArrowChain s (φ s')) :
    RootedLabeling s' Λ :=
  fun _ _ r f => κ (r₀ ++ mapChain φ r) (homOfLE (φ.monotone (leOfHom f)))

variable {κ : RootedLabeling s Λ} {φ : P ↪o Q} {r₀ : ArrowChain s (φ s')}

theorem rootedLabels_pullbackLabeling {x z : P} (r : ArrowChain s' x) (c : ArrowChain x z) :
    rootedLabels (pullbackLabeling κ φ r₀) r c =
      rootedLabels κ (r₀ ++ mapChain φ r) (mapChain φ c) := by
  induction c with
  | nil => rfl
  | cons f hf c ih =>
    rw [rootedLabels_cons, ih, mapChain_append, ← append_assoc]
    rfl

variable [Preorder Λ]

theorem isFalling_pullbackLabeling_iff {x z : P} (r : ArrowChain s' x) (c : ArrowChain x z) :
    IsFalling (pullbackLabeling κ φ r₀) r c ↔ IsFalling κ (r₀ ++ mapChain φ r) (mapChain φ c) := by
  rw [IsFalling, IsFalling, rootedLabels_pullbackLabeling]

/-- **Restriction of CL-labelings.** Let `κ` be a CL-labeling of `Q` and `φ` an order embedding of a
poset `P` with order connected image. If `P` has a distinguished element `s'`, for instance a least
element, and `r₀` is a saturated chain from `s` to `φ s'`, then the labels of the steps above `r₀`
form a CL-labeling of `P` with roots from `s'`. -/
theorem IsCLLabeling.pullback (h : IsCLLabeling κ) (hφ : (Set.range φ).OrdConnected)
    (hr : r₀.IsSaturated) : IsCLLabeling (pullbackLabeling κ φ r₀) := by
  intro x z r hr' m
  obtain ⟨d, ⟨hd, -⟩, hi, hu⟩ := h (r₀ ++ mapChain φ r)
    (isSaturated_append.mpr ⟨hr, (isSaturated_mapChain hφ r).mpr hr'⟩)
    (homOfLE (φ.monotone (leOfHom m)))
  obtain ⟨c, rfl⟩ := mapChain_surjective hφ d
  refine ⟨c, ⟨(isSaturated_mapChain hφ c).mp hd, Subsingleton.elim _ _⟩, ?_, fun e he _ hne => ?_⟩
  · rwa [IsRising, rootedLabels_pullbackLabeling]
  · rw [IsRising, rootedLabels_pullbackLabeling, rootedLabels_pullbackLabeling]
    exact hu _ ((isSaturated_mapChain hφ e).mpr he) (Subsingleton.elim _ _)
      fun h' => hne (mapChain_injective h')

end Pullback

/-! ### Intervals -/

section Interval

variable {Q : Type u} [PartialOrder Q] [Finite Q] {Λ : Type w} [Preorder Λ] {s x z : Q}
  {κ : RootedLabeling s Λ} {r : ArrowChain s x}

/-- The open interval as the interior of the closed interval. -/
def iooEmbedding (x z : Q) : Set.Ioo x z ↪o Set.Icc x z where
  toFun y := ⟨y.1, y.2.1.le, y.2.2.le⟩
  inj' _ _ h := Subtype.ext (congrArg (fun p : Set.Icc x z => p.1) h)
  map_rel_iff' := Iff.rfl

omit [Finite Q] in
theorem exists_iooEmbedding_iff [h : Fact (x ≤ z)] (y : Set.Icc x z) :
    (∃ p, iooEmbedding x z p = y) ↔ y ≠ ⊥ ∧ y ≠ ⊤ := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fun h' => p.2.1.ne' (congrArg Subtype.val h'),
      fun h' => p.2.2.ne (congrArg Subtype.val h')⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨y.1, lt_of_le_of_ne y.2.1 fun h' => h₁ (Subtype.ext h'.symm),
      lt_of_le_of_ne y.2.2 fun h' => h₂ (Subtype.ext h')⟩, rfl⟩

omit [Finite Q] in
theorem ordConnected_range_subtype (S : Set Q) [hS : S.OrdConnected] :
    (Set.range (OrderEmbedding.subtype (· ∈ S))).OrdConnected := by
  have : Set.range (OrderEmbedding.subtype (· ∈ S)) = S := Subtype.range_coe
  rwa [this]

/-- The labeling of the closed interval `[x, z]` given by the root `r`. -/
abbrev intervalLabeling (κ : RootedLabeling s Λ) (r : ArrowChain s x) (z : Q) [Fact (x ≤ z)] :
    RootedLabeling (⊥ : Set.Icc x z) Λ :=
  pullbackLabeling κ (OrderEmbedding.subtype (· ∈ Set.Icc x z)) r

omit [Finite Q] in
/-- **Every rooted interval of a poset with a CL-labeling has a CL-labeling.** -/
theorem IsCLLabeling.interval (h : IsCLLabeling κ) (hr : r.IsSaturated) [Fact (x ≤ z)] :
    IsCLLabeling (intervalLabeling κ r z) :=
  h.pullback (φ := OrderEmbedding.subtype (· ∈ Set.Icc x z)) (ordConnected_range_subtype _) hr

omit [Finite Q] in
/-- The falling chains of `[x, z]` for the labeling of the interval are the falling chains of `Q`
from `x` to `z` with root `r`. -/
noncomputable def fallingEquiv (κ : RootedLabeling s Λ) (r : ArrowChain s x) (z : Q)
    [Fact (x ≤ z)] (p : ℕ → Prop) :
    {c : SaturatedChain (⊥ : Set.Icc x z) ⊤ // IsFalling (intervalLabeling κ r z) (.nil ⊥) c.1 ∧
        p c.1.length} ≃
      {c : SaturatedChain x z // IsFalling κ r c.1 ∧ p c.1.length} :=
  (mapSaturatedChain (φ := OrderEmbedding.subtype (· ∈ Set.Icc x z))
    (ordConnected_range_subtype _) ⊥ ⊤).subtypeEquiv fun c => by
      refine and_congr ?_ ?_
      · exact (isFalling_pullbackLabeling_iff (.nil ⊥) c.1).trans
          (iff_of_eq (congrArg (fun q => IsFalling κ q (mapChain _ c.1)) (append_nil r)))
      · exact iff_of_eq (congrArg p (length_mapChain _ c.1).symm)

/-- **Open intervals are shellable.** Let `κ` be a CL-labeling of the finite poset `Q` with roots
from `s`, for instance from the least element, and let there be a saturated chain from `s` to
`x`. If the open interval `(x, z)` is not empty, its order complex is shellable. -/
theorem IsCLLabeling.isNonpureShellable_Ioo (h : IsCLLabeling κ) (hr : r.IsSaturated)
    [Nonempty (Set.Ioo x z)] :
    IsNonpureShellable (orderComplex (Set.Ioo x z)).toPreAbstractSimplicialComplex := by
  have : Fact (x ≤ z) := ⟨let ⟨y⟩ := ‹Nonempty (Set.Ioo x z)›; (y.2.1.trans y.2.2).le⟩
  exact (h.interval (z := z) hr).isNonpureShellable_orderComplex exists_iooEmbedding_iff

/-- **The homotopy type of open intervals.** Let `κ` be a CL-labeling of the finite poset `Q` and
let `r` be a saturated chain from `s` to `x`. If the open interval `(x, z)` is not empty, its order
complex is homotopy equivalent to a wedge of spheres, with one sphere of dimension `|c| - 2` for
each falling chain `c` from `x` to `z` with root `r`. -/
theorem IsCLLabeling.nonempty_homotopyEquiv_sphereWedge_Ioo (h : IsCLLabeling κ)
    (hr : r.IsSaturated) [Nonempty (Set.Ioo x z)] :
    Nonempty (Nerve.Poly (orderComplex (Set.Ioo x z)).toPreAbstractSimplicialComplex ≃ₕ
      TopCat.sphereWedge.{u} fun c : {c : SaturatedChain x z // IsFalling κ r c.1} =>
        c.1.1.length - 2) := by
  have : Fact (x ≤ z) := ⟨let ⟨y⟩ := ‹Nonempty (Set.Ioo x z)›; (y.2.1.trans y.2.2).le⟩
  obtain ⟨φ⟩ := (h.interval (z := z) hr).nonempty_homotopyEquiv_sphereWedge exists_iooEmbedding_iff
  let e := ((Equiv.subtypeEquivRight fun c => (and_true _).symm.to_iff).trans
    (fallingEquiv κ r z fun _ => True)).trans (Equiv.subtypeEquivRight fun c => (and_true _).to_iff)
  obtain ⟨ψ⟩ := nonempty_sphereWedge_homeomorph e fun c => c.1.1.length - 2
  have hd : (fun c => (e c).1.1.length - 2) = fun c => c.1.1.length - 2 :=
    funext fun c => congrArg (· - 2) (length_mapChain _ c.1.1)
  rw [hd] at ψ
  exact ⟨φ.trans ψ.toHomotopyEquiv⟩

/-- **The Betti numbers of open intervals.** Let `κ` be a CL-labeling of the finite poset `Q` and
let `r` be a saturated chain from `s` to `x`. If the open interval `(x, z)` is not empty, the rank
of its reduced cohomology in degree `n` is the number of the falling chains from `x` to `z` with
root `r` and `n + 2` steps. -/
theorem IsCLLabeling.finrank_reducedCellCohomology_Ioo (h : IsCLLabeling κ) (hr : r.IsSaturated)
    [Nonempty (Set.Ioo x z)] (R : Type w') [Ring R] [StrongRankCondition R] (n : ℕ) :
    Module.finrank R (reducedCellCohomology R R (nerve (Set.Ioo x z)) n) =
      Nat.card {c : SaturatedChain x z // IsFalling κ r c.1 ∧ c.1.length = n + 2} := by
  have : Fact (x ≤ z) := ⟨let ⟨y⟩ := ‹Nonempty (Set.Ioo x z)›; (y.2.1.trans y.2.2).le⟩
  rw [(h.interval (z := z) hr).finrank_reducedCellCohomology exists_iooEmbedding_iff]
  exact Nat.card_congr (fallingEquiv κ r z (· = n + 2))

/-- **The Möbius function and the falling chains.** Let `κ` be a CL-labeling of the finite poset `Q`
and let `r` be a saturated chain from `s` to `x`. For all `z ≥ x` the value `μ x z` is the sum of
`(-1) ^ |c|` over the falling chains `c` from `x` to `z` with root `r`. -/
theorem IsCLLabeling.mu_eq_finsum [LocallyFiniteOrder Q] [DecidableEq Q] (h : IsCLLabeling κ)
    (hr : r.IsSaturated) (hxz : x ≤ z) : IncidenceAlgebra.mu ℤ x z =
      ∑ᶠ c : {c : SaturatedChain x z // IsFalling κ r c.1}, (-1 : ℤ) ^ c.1.1.length := by
  have huniq : ∀ (c₀ : SaturatedChain x z), (∀ c : SaturatedChain x z, c = c₀) →
      IsFalling κ r c₀.1 → ∑ᶠ c : {c : SaturatedChain x z // IsFalling κ r c.1},
        (-1 : ℤ) ^ c.1.1.length = (-1) ^ c₀.1.length := fun c₀ h₀ h₀' =>
    finsum_eq_single _ ⟨c₀, h₀'⟩ fun c hc => (hc (Subtype.ext (h₀ c.1))).elim
  by_cases hlt : x < z
  · by_cases hcov : x ⋖ z
    · rw [huniq ⟨covCons hcov (.nil z), (isSaturated_covCons _ _).mpr trivial⟩ (fun c => ?_)
        (List.isChain_singleton _)]
      · rw [length_covCons, length_nil, IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hcov.ne,
          show Finset.Ico x z = {x} by rw [← Finset.coe_inj, Finset.coe_Ico, hcov.Ico_eq,
            Finset.coe_singleton], Finset.sum_singleton, IncidenceAlgebra.mu_self]
        rfl
      · obtain ⟨y, hy, d, hd, -⟩ := exists_eq_covCons c.2 hcov.ne
        obtain rfl := (hcov.eq_or_eq hy.le d.le).resolve_left hy.ne'
        exact Subtype.ext (by rw [hd, d.eq_nil])
    · obtain ⟨y, h₁, h₂⟩ := (not_covBy_iff hlt).mp hcov
      have : Fact (x ≤ z) := ⟨hxz⟩
      classical
      let _ : LocallyFiniteOrder (Set.Icc x z) := Subtype.instLocallyFiniteOrder _
      have h' := (h.interval (z := z) hr).mu_bot_top ⟨⟨y, h₁.le, h₂.le⟩,
        fun e => h₁.ne' (congrArg Subtype.val e), fun e => h₂.ne (congrArg Subtype.val e)⟩
      refine (mu_eq_mu_of_orderEmbedding (OrderEmbedding.subtype (· ∈ Set.Icc x z))
        (a := ⊥) (b := ⊤) fun y hy => ⟨⟨y, hy⟩, rfl⟩).trans (h'.trans ?_)
      let e := ((Equiv.subtypeEquivRight fun c => (and_true _).symm.to_iff).trans
        (fallingEquiv κ r z fun _ => True)).trans
          (Equiv.subtypeEquivRight fun c => (and_true _).to_iff)
      refine (finsum_congr fun c => ?_).trans
        (finsum_comp_equiv e (f := fun c => (-1 : ℤ) ^ c.1.1.length))
      exact congrArg _ (length_mapChain _ c.1.1).symm
  · obtain rfl := hxz.eq_of_not_lt hlt
    rw [huniq ⟨.nil x, trivial⟩ (fun c => Subtype.ext c.1.eq_nil) List.isChain_nil,
      IncidenceAlgebra.mu_self]
    rfl

end Interval

end TopComb.LexShelling
