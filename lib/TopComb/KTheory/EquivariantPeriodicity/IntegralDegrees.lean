module

public import TopComb.KTheory.EquivariantPeriodicity.PairPeriodicity

/-!
# The groups `K_G^m(X, A)` in all integral degrees

Let `G` be a finite group and let `(X, A)` be a pair of a compact Hausdorff `G`-space and a closed
`G`-subspace. The groups `K_G^{-n}(X, A)`, `n ≥ 0`, are extended to positive degrees by periodicity:
`K_G^m(X, A) = K_G^{-m}(X, A)` for `m ≥ 0`, which is the group in the degree `m - 2m`. Hence
`K_G^m = K_G^{-|m|}` for all integers `m`.

* `TopComb.integralK`, `TopComb.integralKMap`: the groups `K_G^m(X, A)` and the induced maps.
* `TopComb.integralKBott`: the periodicity isomorphisms `K_G^{m+2}(X, A) ≅ K_G^m(X, A)`.
* `TopComb.integralKBoundary`: the connecting homomorphisms `K_G^m(A) → K_G^{m+1}(X, A)`. For
  `m < 0` these are the connecting homomorphisms of the groups `K_G^{-n}`; for `m ≥ 0` they are the
  composites with the periodicity isomorphisms. They are natural and commute with the periodicity
  isomorphisms (`TopComb.integralKBoundary_natural`, `TopComb.integralKBoundary_integralKBott`).
* `TopComb.exact_integralK_space`, `TopComb.exact_integralK_sub`, `TopComb.exact_integralK_pair`:
  the long exact sequence, which is infinite in both directions.
* `TopComb.exact_hexagon`: the exact sequence of six terms.
* `TopComb.integralKCartanEquiv`: the splitting of `K_G^m(X, A)_(p)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

universe u

namespace TopComb

open BurnsideRing PointedGSpace GTopPair

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **The groups `K_G^m(X, A)`**, `m ∈ ℤ`, for a finite group `G`. In the degrees `m = -n ≤ 0` these
are the groups `degreeK n P`. In positive degrees they are defined by periodicity,
`K_G^m(X, A) = K_G^{m - 2m}(X, A)`. -/
abbrev integralK (m : ℤ) (P : GTopPair G) :
    Submodule (repRing ℂ G) (ContinuousK G (suspendedPair m.natAbs P)) := degreeK m.natAbs P

/-- The homomorphism `K_G^m(X', A') → K_G^m(X, A)` induced by a `G`-map of pairs. -/
def integralKMap (m : ℤ) {P Q : GTopPair G} (f : P ⟶ Q) :
    integralK m Q →ₗ[repRing ℂ G] integralK m P := degreeKMap m.natAbs f

theorem integralKMap_id (m : ℤ) (P : GTopPair G) : integralKMap m (𝟙 P) = LinearMap.id :=
  degreeKMap_id m.natAbs P

theorem integralKMap_comp (m : ℤ) {P Q R : GTopPair G} (f : P ⟶ Q) (g : Q ⟶ R) :
    integralKMap m (f ≫ g) = (integralKMap m f).comp (integralKMap m g) :=
  degreeKMap_comp m.natAbs f g

theorem integralKMap_homotopic (m : ℤ) {P Q : GTopPair G} [CompactSpace P.carrier] {f g : P ⟶ Q}
    (h : GHomotopic f g) : integralKMap m f = integralKMap m g :=
  degreeKMap_homotopic m.natAbs h

/-- The identification of the groups `K_G^m(X, A)` and `K_G^{m'}(X, A)` for `m = m'`. -/
def integralKCongr {m m' : ℤ} (h : m = m') (P : GTopPair G) :
    integralK m P ≃ₗ[repRing ℂ G] integralK m' P := by
  subst h
  exact .refl _ _

theorem integralKCongr_rfl {m : ℤ} (P : GTopPair G) (y : integralK m P) :
    integralKCongr rfl P y = y := rfl

variable [Finite G]

section Definitions

variable (P : GTopPair G) [CompactSpace P.carrier] [T2Space P.carrier]
  (hP : IsClosed (P.sub : Set P.carrier))

/-- **The periodicity isomorphism** `K_G^{m+2}(X, A) ≅ K_G^m(X, A)`, `m ∈ ℤ`. -/
def integralKBott : ∀ m : ℤ, integralK (m + 2) P ≃ₗ[repRing ℂ G] integralK m P
  | .ofNat k => (degreeKBott k P hP).symm
  | .negSucc 0 => LinearEquiv.refl _ (degreeK 1 P)
  | .negSucc 1 => degreeKBott 0 P hP
  | .negSucc (n + 2) => degreeKBott (n + 1) P hP

/-- The periodicity isomorphism of the closed subspace `A`. -/
def subBott (n : ℕ) : degreeK n (ofSpace P.sub : GTopPair G) ≃ₗ[repRing ℂ G]
    degreeK (n + 2) (ofSpace P.sub : GTopPair G) :=
  have : CompactSpace P.sub := isCompact_iff_compactSpace.1 hP.isCompact
  degreeKBott n (ofSpace P.sub) isClosed_empty

/-- The periodicity isomorphisms `K_G^{m+2}(A) ≅ K_G^m(A)` of the closed subspace `A`. -/
def integralSubBott (m : ℤ) : integralK (m + 2) (ofSpace P.sub : GTopPair G) ≃ₗ[repRing ℂ G]
    integralK m (ofSpace P.sub : GTopPair G) :=
  have : CompactSpace P.sub := isCompact_iff_compactSpace.1 hP.isCompact
  integralKBott (ofSpace P.sub) isClosed_empty m

/-- **The connecting homomorphism** `K_G^m(A) → K_G^{m+1}(X, A)`, `m ∈ ℤ`. -/
def integralKBoundary : ∀ m : ℤ,
    integralK m (ofSpace P.sub : GTopPair G) →ₗ[repRing ℂ G] integralK (m + 1) P
  | .ofNat k => degreeKBoundary (k + 1) P hP ∘ₗ (subBott P hP k).toLinearMap
  | .negSucc 0 => degreeKBoundary 0 P hP
  | .negSucc (n + 1) => degreeKBoundary (n + 1) P hP

theorem integralKBott_natCast (k : ℕ) (y : degreeK (k + 2) P) :
    integralKBott P hP (k : ℤ) y = (degreeKBott k P hP).symm y := rfl

theorem integralKBoundary_natCast (k : ℕ) (z : degreeK k (ofSpace P.sub : GTopPair G)) :
    integralKBoundary P hP (k : ℤ) z = degreeKBoundary (k + 1) P hP (subBott P hP k z) := rfl

/-- In the degree `m = -1` the connecting homomorphism is `K_G^{-1}(A) → K_G^0(X, A)`. -/
theorem integralKBoundary_neg_one (z : degreeK 1 (ofSpace P.sub : GTopPair G)) :
    integralKBoundary P hP (-1) z = degreeKBoundary 0 P hP z := rfl

/-- In the degree `m = -n-2` the connecting homomorphism is `K_G^{-n-2}(A) → K_G^{-n-1}(X, A)`. -/
theorem integralKBoundary_negSucc_succ (n : ℕ)
    (z : degreeK (n + 2) (ofSpace P.sub : GTopPair G)) :
    integralKBoundary P hP (.negSucc (n + 1)) z = degreeKBoundary (n + 1) P hP z := rfl

end Definitions

/-! ### The long exact sequence -/

section Sequence

variable (P : GTopPair G) [CompactSpace P.carrier] [T2Space P.carrier]
  (hP : IsClosed (P.sub : Set P.carrier))

include hP

theorem subBott_natural_fromSub (n : ℕ) (y : degreeK n (ofSpace P.carrier : GTopPair G)) :
    subBott P hP n (degreeKMap n P.fromSub y) = degreeKMap (n + 2) P.fromSub
      (degreeKBott n (ofSpace P.carrier : GTopPair G) isClosed_empty y) :=
  have : CompactSpace P.sub := isCompact_iff_compactSpace.1 hP.isCompact
  degreeKBott_natural n isClosed_empty isClosed_empty P.fromSub y

theorem degreeKBoundary_subBott (n : ℕ) (z : degreeK (n + 1) (ofSpace P.sub : GTopPair G)) :
    degreeKBoundary (n + 2) P hP (subBott P hP (n + 1) z) =
      degreeKBott n P hP (degreeKBoundary n P hP z) :=
  have : CompactSpace P.sub := isCompact_iff_compactSpace.1 hP.isCompact
  degreeKBoundary_degreeKBott n hP z

/-- **The long exact sequence in all integral degrees**, exactness of
`K_G^m(X, A) → K_G^m(X) → K_G^m(A)`. -/
theorem exact_integralK_space (m : ℤ) :
    Function.Exact (integralKMap m P.toPair) (integralKMap m P.fromSub) :=
  exact_degreeK_space m.natAbs P hP

/-- **The long exact sequence in all integral degrees**, exactness of
`K_G^m(X) → K_G^m(A) → K_G^{m+1}(X, A)`. -/
theorem exact_integralK_sub : ∀ m : ℤ,
    Function.Exact (integralKMap m P.fromSub) (integralKBoundary P hP m)
  | .ofNat k => fun z ↦ by
    refine (exact_degreeK_sub (k + 1) P hP (subBott P hP k z)).trans ?_
    refine (degreeKBott k (ofSpace P.carrier : GTopPair G) isClosed_empty).surjective.exists.trans
      (exists_congr fun y ↦ ?_)
    exact (Eq.congr_left (subBott_natural_fromSub P hP k y).symm).trans
      (subBott P hP k).injective.eq_iff
  | .negSucc 0 => exact_degreeK_sub 0 P hP
  | .negSucc (n + 1) => exact_degreeK_sub (n + 1) P hP

/-- **The long exact sequence in all integral degrees**, exactness of
`K_G^m(A) → K_G^{m+1}(X, A) → K_G^{m+1}(X)`. -/
theorem exact_integralK_pair : ∀ m : ℤ,
    Function.Exact (integralKBoundary P hP m) (integralKMap (m + 1) P.toPair)
  | .ofNat k => fun w ↦
    (exact_degreeK_pair (k + 1) P hP w).trans (subBott P hP k).surjective.exists
  | .negSucc 0 => exact_degreeK_pair 0 P hP
  | .negSucc (n + 1) => exact_degreeK_pair (n + 1) P hP

/-- The connecting homomorphisms commute with the periodicity isomorphisms. -/
theorem integralKBoundary_integralKBott : ∀ (m : ℤ)
    (z : integralK (m + 2) (ofSpace P.sub : GTopPair G)),
    integralKBoundary P hP m (integralSubBott P hP m z) =
      integralKBott P hP (m + 1)
        (integralKCongr (add_right_comm m 2 1) P (integralKBoundary P hP (m + 2) z))
  | .ofNat k => fun z ↦ by
    refine (congrArg (degreeKBoundary (k + 1) P hP) ((subBott P hP k).apply_symm_apply z)).trans ?_
    exact ((degreeKBott (k + 1) P hP).symm_apply_eq.2
      (degreeKBoundary_subBott P hP (k + 1) z)).symm
  | .negSucc 0 => fun z ↦
    ((degreeKBott 0 P hP).symm_apply_eq.2 (degreeKBoundary_subBott P hP 0 z)).symm
  | .negSucc 1 => fun z ↦ rfl
  | .negSucc 2 => fun z ↦ degreeKBoundary_subBott P hP 0 z
  | .negSucc (n + 3) => fun z ↦ degreeKBoundary_subBott P hP (n + 1) z

variable {P} {Q : GTopPair G} [CompactSpace Q.carrier] [T2Space Q.carrier]
  (hQ : IsClosed (Q.sub : Set Q.carrier))

/-- The periodicity isomorphisms are natural for maps of pairs. -/
theorem integralKBott_natural (f : P ⟶ Q) : ∀ (m : ℤ) (y : integralK (m + 2) Q),
    integralKBott P hP m (integralKMap (m + 2) f y) =
      integralKMap m f (integralKBott Q hQ m y)
  | .ofNat k => fun y ↦ by
    obtain ⟨y, rfl⟩ := (degreeKBott k Q hQ).surjective y
    refine ((degreeKBott k P hP).symm_apply_eq.2 (degreeKBott_natural k hP hQ f y).symm).trans ?_
    exact congrArg (degreeKMap k f) ((degreeKBott k Q hQ).symm_apply_apply y).symm
  | .negSucc 0 => fun _ ↦ rfl
  | .negSucc 1 => fun y ↦ degreeKBott_natural 0 hP hQ f y
  | .negSucc (n + 2) => fun y ↦ degreeKBott_natural (n + 1) hP hQ f y

/-- The connecting homomorphisms are natural for maps of pairs. -/
theorem integralKBoundary_natural (f : P ⟶ Q) : ∀ (m : ℤ)
    (z : integralK m (ofSpace Q.sub : GTopPair G)),
    integralKBoundary P hP m (integralKMap m (ofMap (subMap f)) z) =
      integralKMap (m + 1) f (integralKBoundary Q hQ m z)
  | .ofNat k => fun z ↦ by
    have : CompactSpace P.sub := isCompact_iff_compactSpace.1 hP.isCompact
    have : CompactSpace Q.sub := isCompact_iff_compactSpace.1 hQ.isCompact
    have h : subBott P hP k (degreeKMap k (ofMap (subMap f)) z) =
        degreeKMap (k + 2) (ofMap (subMap f)) (subBott Q hQ k z) :=
      degreeKBott_natural k isClosed_empty isClosed_empty (ofMap (subMap f)) z
    exact (congrArg (degreeKBoundary (k + 1) P hP) h).trans
      (degreeKBoundary_natural (k + 1) P hP hQ f _)
  | .negSucc 0 => degreeKBoundary_natural 0 P hP hQ f
  | .negSucc (n + 1) => degreeKBoundary_natural (n + 1) P hP hQ f

end Sequence

/-! ### The exact sequence of six terms -/

section Hexagon

variable (P : GTopPair G) [CompactSpace P.carrier] [T2Space P.carrier]
  (hP : IsClosed (P.sub : Set P.carrier))

/-- The homomorphism `K_G^0(A) → K_G^{-1}(X, A)`, the composite of the periodicity isomorphism
`K_G^0(A) ≅ K_G^{-2}(A)` and the connecting homomorphism. -/
def evenBoundary : degreeK 0 (ofSpace P.sub : GTopPair G) →ₗ[repRing ℂ G] degreeK 1 P :=
  degreeKBoundary 1 P hP ∘ₗ (subBott P hP 0).toLinearMap

/-- **The exact sequence of six terms** of a pair,
`K_G^0(X, A) → K_G^0(X) → K_G^0(A) → K_G^{-1}(X, A) → K_G^{-1}(X) → K_G^{-1}(A) → K_G^0(X, A)`. -/
theorem exact_hexagon :
    Function.Exact (degreeKMap 0 P.toPair) (degreeKMap 0 P.fromSub) ∧
    Function.Exact (degreeKMap 0 P.fromSub) (evenBoundary P hP) ∧
    Function.Exact (evenBoundary P hP) (degreeKMap 1 P.toPair) ∧
    Function.Exact (degreeKMap 1 P.toPair) (degreeKMap 1 P.fromSub) ∧
    Function.Exact (degreeKMap 1 P.fromSub) (degreeKBoundary 0 P hP) ∧
    Function.Exact (degreeKBoundary 0 P hP) (degreeKMap 0 P.toPair) :=
  ⟨exact_degreeK_space 0 P hP, exact_integralK_sub P hP (.ofNat 0),
    exact_integralK_pair P hP (.ofNat 0), exact_degreeK_space 1 P hP, exact_degreeK_sub 0 P hP,
    exact_degreeK_pair 0 P hP⟩

end Hexagon

/-! ### The splitting -/

section Splitting

variable (p : ℕ) [Fact p.Prime]

/-- **The splitting of `K_G^m(X, A)_(p)`**, `m ∈ ℤ`, into the localizations at the prime ideals
`q(H, p)` of the `p`-regular Cartan subgroups `H`, up to conjugation. -/
def integralKCartanEquiv (m : ℤ) (P : GTopPair G) :
    LocalizedModule (pSubmonoid G p) (integralK m P) ≃ₗ[BurnsideRing G]
      ∀ i : RegularCartanClass G p,
        LocalizedModule (primeIdeal i.val.out p).primeCompl (integralK m P) :=
  degreeKCartanEquiv p m.natAbs P

/-- The splitting commutes with the periodicity isomorphisms. -/
theorem integralKCartanEquiv_bott (P : GTopPair G) [CompactSpace P.carrier] [T2Space P.carrier]
    (hP : IsClosed (P.sub : Set P.carrier)) (m : ℤ)
    (y : LocalizedModule (pSubmonoid G p) (integralK (m + 2) P)) (i : RegularCartanClass G p) :
    integralKCartanEquiv p m P (LocalizedModule.map _
        ((integralKBott P hP m).toLinearMap.restrictScalars (BurnsideRing G)) y) i =
      LocalizedModule.map _ ((integralKBott P hP m).toLinearMap.restrictScalars (BurnsideRing G))
        (integralKCartanEquiv p (m + 2) P y i) := cartanProductEquiv_map _ y i

/-- The splitting commutes with the connecting homomorphisms. -/
theorem integralKCartanEquiv_boundary (P : GTopPair G) [CompactSpace P.carrier]
    [T2Space P.carrier] (hP : IsClosed (P.sub : Set P.carrier)) (m : ℤ)
    (y : LocalizedModule (pSubmonoid G p) (integralK m (ofSpace P.sub : GTopPair G)))
    (i : RegularCartanClass G p) :
    integralKCartanEquiv p (m + 1) P (LocalizedModule.map _
        ((integralKBoundary P hP m).restrictScalars (BurnsideRing G)) y) i =
      LocalizedModule.map _ ((integralKBoundary P hP m).restrictScalars (BurnsideRing G))
        (integralKCartanEquiv p m (ofSpace P.sub) y i) := cartanProductEquiv_map _ y i

/-- The splitting is natural for maps of pairs. -/
theorem integralKCartanEquiv_natural (m : ℤ) {P Q : GTopPair G} (f : P ⟶ Q)
    (y : LocalizedModule (pSubmonoid G p) (integralK m Q)) (i : RegularCartanClass G p) :
    integralKCartanEquiv p m P (LocalizedModule.map _
        ((integralKMap m f).restrictScalars (BurnsideRing G)) y) i =
      LocalizedModule.map _ ((integralKMap m f).restrictScalars (BurnsideRing G))
        (integralKCartanEquiv p m Q y i) := cartanProductEquiv_map _ y i

end Splitting

end TopComb
