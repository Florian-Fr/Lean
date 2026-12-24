module

public import TopComb.Cech.FloydEuler
public import TopComb.Smith.Spheres
public import TopComb.Cech.Finitistic

@[expose] public section

/-!
# Smith's theorems on spheres and disks in Čech cohomology

Bredon, *Introduction to Compact Transformation Groups*, Section III.7, Theorem 7.11 (p. 145):
if a `p`-group `G` acts on a paracompact Hausdorff finitistic space `X` which is a mod `p` Čech
cohomology `n`-sphere, then `X^G` is a mod `p` Čech cohomology `r`-sphere for some
`−1 ≤ r ≤ n` (`r = −1` meaning that `X^G` is empty), and `n − r` is even if `p` is odd
(`Cech.fixed_isModCohomologySphere`); the same holds for mod `p` Čech cohomology `n`-disks
`(X, A)`, `A` closed and invariant, with `0 ≤ r ≤ n` (`Cech.fixed_isModCohomologyDisk`).

The proof is that of Theorems III.5.1 and III.5.2 (pp. 129–130):

* **Basic facts on Čech cohomology.** Homeomorphic pairs have isomorphic Čech cohomology
  (`Cech.cohomologyIsoOfHomeomorph`); a nonempty space has `Ȟ⁰(X; 𝔽_p) ≠ 0`
  (`Cech.one_le_rankENat_cohomology_zero`, through a retraction onto a point, whose Čech
  cohomology is that of the nerve of the covering `{pt}`), and the Čech cohomology of the empty
  space vanishes (`Cech.rankENat_cohomology_of_isEmpty`); both hold over every field
  (`Cech.one_le_rankENat_cohomology_zero_field`, `Cech.rankENat_cohomology_of_isEmpty_field`).
* **Fixed point sets.** For a normal subgroup `H` of `G`, `G/H` acts on `X^H` by homeomorphisms
  and `(X^H)^{G/H} ≃ₜ X^G` (`Cech.fixedPointsQuotientHomeomorph`); `X^H` is closed, hence
  paracompact and finitistic (`Cech.Finitistic.fixedPoints`).
* **The prime-order case** (`Cech.prime_fixed_isModCohomologySphere`,
  `Cech.prime_fixed_isModCohomologyDisk`): Theorem 7.9 bounds the ranks of `Ȟ*(X^G, A^G)` by
  those of `Ȟ*(X, A)` in every range of degrees `≥ m`, and Theorem 7.10 gives
  `χ(X^G, A^G) ≡ χ(X, A) (mod p)` (`Cech.exists_fixed_ranks`); the numerical statements
  `Smith.sphere_ranks_or` and `Smith.exists_disk_ranks` conclude.
* **`p`-groups**, by induction on `|G|` through a normal subgroup of order `p`.

Mod `p` Čech cohomology spheres and disks are defined by the ranks of the Čech cohomology with
coefficients `Smith.fieldCoeff (ZMod p)`, as in the simplicial definitions
(`Smith.IsModCohomologySphere`, `Smith.IsModCohomologyDisk`): unreduced, `Ȟ⁰` of rank `2` for
the `0`-sphere.
-/

noncomputable section

open Set CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u v

section Homeomorph

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]
  (k : NerveKind) (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Maps equal to the identity**: a map `f : X → X` with `f = id` induces the identity on
Čech cohomology. -/
theorem cohomologyMap_eq_id {f : X → X} (hf : Continuous f)
    (hfe : ∀ (c : PUnit.{1}) x, f (c • x) = c • f x) (hfid : f = id) {A : Set X}
    (hA : A ⊆ f ⁻¹' A) : cohomologyMap k M n hf hfe hA = 𝟙 _ := by
  subst hfid
  exact cohomologyMap_id hf hfe hA

/-- **Čech cohomology is invariant under homeomorphisms**: a homeomorphism `e : X ≃ₜ Y` with
`e⁻¹(B) = A` induces `Ȟⁿ(Y, B; M) ≅ Ȟⁿ(X, A; M)`. -/
def cohomologyIsoOfHomeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (hAB : e ⁻¹' B = A) :
    cohomology PUnit.{1} Y B M n k ≅ cohomology PUnit.{1} X A M n k where
  hom := cohomologyMap k M n e.continuous (fun _ _ => rfl) hAB.ge
  inv := cohomologyMap k M n e.symm.continuous (fun _ _ => rfl) fun y hy => by
    rw [← hAB, mem_preimage, mem_preimage, e.apply_symm_apply]
    exact hy
  hom_inv_id := (cohomologyMap_comp e.symm.continuous (fun _ _ => rfl) e.continuous
    (fun _ _ => rfl) (e.continuous.comp e.symm.continuous) (fun _ _ => rfl) _ hAB.ge
    fun y hy => by simpa using hy).symm.trans
      (cohomologyMap_eq_id k M n _ _ e.self_comp_symm _)
  inv_hom_id := (cohomologyMap_comp e.continuous (fun _ _ => rfl) e.symm.continuous
    (fun _ _ => rfl) (e.symm.continuous.comp e.continuous) (fun _ _ => rfl) hAB.ge _
    fun x hx => by simpa using hx).symm.trans
      (cohomologyMap_eq_id k M n _ _ e.symm_comp_self _)

end Homeomorph

section Point

variable (p : ℕ) [Fact p.Prime]

/-- **The subnerve of the empty set**: `K(𝒰|∅)` is empty. -/
theorem GCovering.nerveRel_empty {G : Type*} [Group G] {X : Type u}
    [TopologicalSpace X] [MulAction G X] (𝒰 : GCovering G X) : 𝒰.nerveRel ∅ = ⊥ :=
  SetLike.ext fun _ => ⟨fun h => absurd (GCovering.mem_nerveRel.mp h).2 (by simp),
    fun h => False.elim h⟩

/-- **The covering `{pt}`** of the one-point space by itself. -/
def pointCovering : Covering PUnit.{u + 1} :=
  GCovering.ofSets {univ} (by simp) (by simp)

/-- **`{pt}` is terminal**: the covering `{pt}` refines every covering of the one-point space,
so it is a terminal object of the coverings ordered by refinement. -/
def isTerminalPointCovering : IsTerminal pointCovering.{u} :=
  IsTerminal.ofUniqueHom (fun 𝒱 => homOfLE fun V hV => by
    obtain ⟨U, hU, hx⟩ := 𝒱.exists_mem PUnit.unit
    refine ⟨U, hU, fun y _ => ?_⟩
    rwa [Subsingleton.elim y PUnit.unit]) fun _ _ => Subsingleton.elim _ _

section Field

variable (k : Type) [Field k]

/-- **The Čech cohomology of a point over a field**: `Ȟ⁰(pt; k) ≠ 0`. -/
theorem one_le_rankENat_cohomology_point_field :
    1 ≤ rankENat k (cohomology PUnit.{1} PUnit.{u + 1} ∅ (Smith.fieldCoeff.{0, u} k) 0) := by
  have := isIso_ι_of_isTerminal isTerminalPointCovering.{u}
    (cohomologyDiagram PUnit.{1} PUnit.{u + 1} .rel ∅ (Smith.fieldCoeff.{0, u} k) 0)
  refine le_of_le_of_eq ?_ (rankENat_congr (asIso (colimit.ι (cohomologyDiagram PUnit.{1}
    PUnit.{u + 1} .rel ∅ (Smith.fieldCoeff.{0, u} k) 0) pointCovering)).toLinearEquiv)
  rw [cohomologyDiagram_obj, GCovering.subnerve_rel, GCovering.nerveRel_empty,
    Smith.relCohomology]
  simp only [Smith.rankENat_cohomology_eq]
  exact Smith.one_le_rankENat_homology_zero _ ⟨univ, rfl, univ_nonempty⟩

/-- **A nonempty space has `Ȟ⁰(X; k) ≠ 0`** over a field `k` (Bredon, proof of Theorem III.5.1,
p. 129, in Čech cohomology). -/
theorem one_le_rankENat_cohomology_zero_field {X : Type u} [TopologicalSpace X] [Nonempty X] :
    1 ≤ rankENat k (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} k) 0) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := (cohomologyMap_comp (k := .rel) (M := Smith.fieldCoeff.{0, u} k) (n := 0)
    (f := fun _ : PUnit.{u + 1} => x) (g := fun _ : X => PUnit.unit) continuous_const
    (fun _ _ => rfl) continuous_const (fun _ _ => rfl) continuous_const (fun _ _ => rfl)
    (empty_subset _) (empty_subset _) (empty_subset _)).symm.trans
      (cohomologyMap_eq_id .rel _ 0 continuous_const _ (funext fun _ => rfl) (empty_subset _))
  have hmono := mono_of_mono_fac h
  refine (one_le_rankENat_cohomology_point_field k).trans
    (OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_injective _
      ((ModuleCat.mono_iff_injective _).mp hmono)))

/-- **The Čech cohomology of the empty space vanishes**, over a field `k`. -/
theorem rankENat_cohomology_of_isEmpty_field {X : Type u} [TopologicalSpace X] [IsEmpty X]
    (A : Set X) (j : ℕ) :
    rankENat k (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} k) j) = 0 := by
  have hz : IsZero (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} k) j) := by
    refine (IsZero.iff_id_eq_zero _).mpr (cohomology_hom_ext fun 𝒰 => ?_)
    have : IsEmpty 𝒰.Vertex := ⟨fun V => isEmptyElim V.nonempty.some⟩
    have h0 : rankENat k (Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) k
        (Smith.fieldCoeff.{0, u} k) j) = 0 := by
      simp only [Smith.relCohomology, Smith.rankENat_cohomology_eq]
      have := Smith.subsingleton_homology_of_isEmpty 𝒰.nerve (k := k) (𝒰.subnerve .rel A) j
      exact rankENat_eq_zero
    have := rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp h0)
    exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _
  have := ModuleCat.subsingleton_of_isZero hz
  exact rankENat_eq_zero

end Field

/-- **The Čech cohomology of a point**: `Ȟ⁰(pt; 𝔽_p) ≠ 0`. -/
theorem one_le_rankENat_cohomology_point :
    1 ≤ rankENat (ZMod p)
      (cohomology PUnit.{1} PUnit.{u + 1} ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0) :=
  one_le_rankENat_cohomology_point_field (ZMod p)

/-- **A nonempty space has `Ȟ⁰(X; 𝔽_p) ≠ 0`** (Bredon, proof of Theorem III.5.1, p. 129, in
Čech cohomology): the map `X → pt` has a right inverse, so `Ȟ⁰(pt) → Ȟ⁰(X)` is injective. -/
theorem one_le_rankENat_cohomology_zero {X : Type u} [TopologicalSpace X] [Nonempty X] :
    1 ≤ rankENat (ZMod p) (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) 0) :=
  one_le_rankENat_cohomology_zero_field (ZMod p)

/-- **The Čech cohomology of the empty space vanishes**: its coverings have empty nerves. -/
theorem rankENat_cohomology_of_isEmpty {X : Type u} [TopologicalSpace X] [IsEmpty X]
    (A : Set X) (j : ℕ) :
    rankENat (ZMod p) (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j) = 0 :=
  rankENat_cohomology_of_isEmpty_field (ZMod p) A j

end Point

section FixedPoints

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- **The fixed point set of a paracompact Hausdorff space is paracompact**, as a closed
subspace. -/
instance paracompactSpace_fixedPoints [ParacompactSpace X] [T2Space X]
    [ContinuousConstSMul G X] :
    ParacompactSpace (fixedPoints G X) :=
  (TauCeti.isClosed_fixedPoints_of_continuousConstSMul (M := G)).isClosedEmbedding_subtypeVal
    |>.paracompactSpace

/-- **The fixed point set of a finitistic Hausdorff space is finitistic**, as a closed subspace
(`Cech.Finitistic.subtype_of_isClosed`). -/
theorem Finitistic.fixedPoints [T2Space X] [ContinuousConstSMul G X] (hX : Finitistic X) :
    Finitistic (fixedPoints G X) :=
  Finitistic.subtype_of_isClosed hX TauCeti.isClosed_fixedPoints_of_continuousConstSMul

variable (G X) in
/-- **Fixed points of the trivial group**: for the trivial group, `X^G = X`. -/
def fixedPointsHomeomorphOfSubsingleton [Subsingleton G] : fixedPoints G X ≃ₜ X where
  toFun := Subtype.val
  invFun x := ⟨x, fun g => by rw [Subsingleton.elim g 1, one_smul]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

variable (H : Subgroup G) [H.Normal]

/-- **`G/H` acts on `X^H` by homeomorphisms** (Bredon, proof of Theorem III.5.1, p. 129). -/
instance continuousConstSMul_quotient_fixedPoints [ContinuousConstSMul G X] :
    ContinuousConstSMul (G ⧸ H) (fixedPoints H X) where
  continuous_const_smul q := by
    induction q using QuotientGroup.induction_on with | H g => ?_
    exact continuous_induced_rng.mpr (((continuous_const_smul g).comp
      continuous_subtype_val).congr fun _ => rfl)

variable (X) in
/-- **`(X^H)^{G/H} ≃ₜ X^G`** (Bredon, proof of Theorem III.5.1, p. 129). -/
def fixedPointsQuotientHomeomorph :
    fixedPoints (G ⧸ H) (fixedPoints H X) ≃ₜ fixedPoints G X where
  toEquiv := Smith.fixedPointsQuotientEquiv H
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

end FixedPoints

section Definitions

variable (p : ℕ)

/-- `X` is a **mod `p` Čech cohomology `n`-sphere** (Bredon, p. 145, as on p. 129):
`Ȟⁱ(X; 𝔽_p)` has rank `1` for `i = 0` and `i = n` (rank `2` in degree `0` if `n = 0`) and
vanishes otherwise. -/
def IsModCohomologySphere (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ i, rankENat (ZMod p) (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i) =
    (((if i = 0 then 1 else 0) + (if i = n then 1 else 0) : ℕ) : ℕ∞)

/-- `(X, A)` is a **mod `p` Čech cohomology `n`-disk** (Bredon, p. 145, as on p. 129):
`Ȟⁱ(X, A; 𝔽_p) = 0` for `i ≠ n` and `Ȟⁿ(X, A; 𝔽_p) ≅ 𝔽_p`. -/
def IsModCohomologyDisk (X : Type u) [TopologicalSpace X] (A : Set X) (n : ℕ) : Prop :=
  ∀ i, rankENat (ZMod p) (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) i) =
    ((if i = n then 1 else 0 : ℕ) : ℕ∞)

variable {p} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- **Invariance of spheres**: mod `p` Čech cohomology spheres are invariant under
homeomorphisms. -/
theorem IsModCohomologySphere.of_homeomorph (e : X ≃ₜ Y) (h : IsModCohomologySphere p X n) :
    IsModCohomologySphere p Y n := fun i => by
  rw [← h i]
  exact congrArg Cardinal.toENat (cohomologyIsoOfHomeomorph .rel
    (Smith.fieldCoeff.{0, u} (ZMod p)) i e preimage_empty).toLinearEquiv.rank_eq

/-- **Invariance of disks**: mod `p` Čech cohomology disks are invariant under homeomorphisms of
pairs. -/
theorem IsModCohomologyDisk.of_homeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (hAB : e ⁻¹' B = A) (h : IsModCohomologyDisk p X A n) : IsModCohomologyDisk p Y B n :=
  fun i => by
    rw [← h i]
    exact congrArg Cardinal.toENat (cohomologyIsoOfHomeomorph .rel
      (Smith.fieldCoeff.{0, u} (ZMod p)) i e hAB).toLinearEquiv.rank_eq

end Definitions

section PrimeOrder

variable {H : Type*} [Group H] [Finite H] {p : ℕ} [Fact p.Prime] {X : Type u}
  [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction H X] [ContinuousConstSMul H X]
  {A : Set X}

/-- **The ranks of the fixed point set, prime order** (Bredon, proofs of Theorems III.5.1 and
III.5.2, p. 129, with Theorems III.7.9 and III.7.10): for `H` of prime order `p`, `X`
finitistic and `A` closed and invariant, if `Ȟʲ(X, A; 𝔽_p)` has finite rank `c j`, vanishing for
`j > n`, then `Ȟʲ(X^H, A^H; 𝔽_p)` has finite rank `a j`, vanishing for `j > n`, with
`∑_{j ≤ n} a j ≤ ∑_{j ≤ n} c j` and `∑ (−1)^j a j ≡ ∑ (−1)^j c j (mod p)`. -/
theorem exists_fixed_ranks (hH : Nat.card H = p) {h₀ : H}
    (hh₀ : ∀ h : H, h ∈ Subgroup.zpowers h₀)
    (hX : Finitistic X) (hAc : IsClosed A) (hA : ∀ h : H, h • A ⊆ A) {n : ℕ} (c : ℕ → ℕ)
    (hc : ∀ j, rankENat (ZMod p)
      (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j) = c j)
    (hcn : ∀ j, n < j → c j = 0) :
    ∃ a : ℕ → ℕ, (∀ j, rankENat (ZMod p)
        (fixedPointsCohomology H X p (Smith.fieldCoeff.{0, u} (ZMod p)) A j) = a j) ∧
      (∀ j, n < j → a j = 0) ∧
      ∑ j ∈ Finset.range (n + 1), a j ≤ ∑ j ∈ Finset.range (n + 1), c j ∧
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * a j ≡
        ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * c j [ZMOD p] :=
  Smith.exists_ranks_of_tsum_Ici_le c hc hcn
    (fun m => le_add_self.trans (floyd_rank_inequality hA _ hAc hH hh₀ hX (i := 1) le_rfl
      (Nat.le_sub_one_of_lt (Fact.out : p.Prime).one_lt) m))
    (floyd_euler_modEq hA _ hAc hH hh₀ hX)

/-- **Theorem III.7.11 for a group of prime order, spheres** (Bredon, p. 145): if `H` has prime
order `p` and acts on a paracompact Hausdorff finitistic space `X` which is a mod `p` Čech
cohomology `n`-sphere, then `X^H` is empty (and `n` is odd if `p` is odd) or a mod `p` Čech
cohomology `r`-sphere for some `r ≤ n`, with `n − r` even if `p` is odd. -/
theorem prime_fixed_isModCohomologySphere (hH : Nat.card H = p) {h₀ : H}
    (hh₀ : ∀ h : H, h ∈ Subgroup.zpowers h₀) (hX : Finitistic X) {n : ℕ}
    (hS : IsModCohomologySphere p X n) :
    (IsEmpty (fixedPoints H X) ∧ (p ≠ 2 → Odd n)) ∨
      ∃ r ≤ n, IsModCohomologySphere p (fixedPoints H X) r ∧ (p ≠ 2 → Even (n - r)) := by
  refine Smith.sphere_ranks_or (Fact.out : p.Prime)
    (fun _ => rankENat_cohomology_of_isEmpty p ∅) (fun he => ?_) (by
      simpa only [fixedPointsCohomology, preimage_empty] using exists_fixed_ranks (n := n) hH hh₀ hX
        isClosed_empty (fun _ => by simp) _ hS
          fun j hj => by simp [show j ≠ 0 by omega, show j ≠ n by omega])
  have : Nonempty (fixedPoints H X) := not_isEmpty_iff.mp he
  exact one_le_rankENat_cohomology_zero p

/-- **Theorem III.7.11 for a group of prime order, disks** (Bredon, p. 145): if `H` has prime
order `p`, `X` is paracompact Hausdorff finitistic, `A` is closed and invariant and `(X, A)` is a
mod `p` Čech cohomology `n`-disk, then `(X^H, A^H)` is a mod `p` Čech cohomology `r`-disk for
some `r ≤ n`, with `n − r` even if `p` is odd. -/
theorem prime_fixed_isModCohomologyDisk (hH : Nat.card H = p) {h₀ : H}
    (hh₀ : ∀ h : H, h ∈ Subgroup.zpowers h₀) (hX : Finitistic X) (hAc : IsClosed A)
    (hA : ∀ h : H, h • A ⊆ A) {n : ℕ} (hD : IsModCohomologyDisk p X A n) :
    ∃ r ≤ n, IsModCohomologyDisk p (fixedPoints H X) (Subtype.val ⁻¹' A) r ∧
      (p ≠ 2 → Even (n - r)) :=
  Smith.exists_disk_ranks (Fact.out : p.Prime) (exists_fixed_ranks hH hh₀ hX hAc hA _ hD
    fun j hj => by simp [show j ≠ n by omega])

end PrimeOrder

section PGroup

variable {p : ℕ} [Fact p.Prime]

/-- **Quotients by subgroups of prime order are smaller**: `|G/H| < |G|` if `|H| = p`. -/
theorem card_quotient_lt_of_card_eq_prime {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hH : Nat.card H = p) : Nat.card (G ⧸ H) < Nat.card G := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  rw [hH] at h
  have hpos : 0 < Nat.card (G ⧸ H) := Nat.card_pos
  have := (Fact.out : p.Prime).one_lt
  nlinarith

/-- **Theorem III.7.11, spheres, by induction on `|G|`** (Bredon, p. 145; the proof of
Theorem III.5.1, p. 129): the statement of `Cech.fixed_isModCohomologySphere` for all `p`-groups
of order `m`. -/
theorem fixed_isModCohomologySphere_of_card (m : ℕ) :
    ∀ {G : Type v} [Group G] [Finite G], Nat.card G = m → IsPGroup p G →
    ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
      [ContinuousConstSMul G X], Finitistic X → ∀ {n : ℕ}, IsModCohomologySphere p X n →
      (IsEmpty (fixedPoints G X) ∧ (p ≠ 2 → Odd n)) ∨
        ∃ r ≤ n, IsModCohomologySphere p (fixedPoints G X) r ∧ (p ≠ 2 → Even (n - r)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ _ hm hG X _ _ _ _ _ hX n hS
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · exact Or.inr ⟨n, le_rfl, hS.of_homeomorph (fixedPointsHomeomorphOfSubsingleton G X).symm,
      fun _ => by simp⟩
  · obtain ⟨H, hHn, hHp⟩ := Smith.exists_normal_subgroup_card_eq_prime hG
    have : Fact (Nat.card H).Prime := hHp ▸ inferInstance
    obtain ⟨h₀, hh₀⟩ := (isCyclic_of_prime_card (p := Nat.card H) rfl).exists_generator
    rcases prime_fixed_isModCohomologySphere hHp hh₀ hX hS with ⟨he, hpar⟩ |
      ⟨r₁, hr₁, hS₁, hpar₁⟩
    · exact Or.inl ⟨Smith.isEmpty_fixedPoints_of_subgroup H he, hpar⟩
    · rcases ih _ (hm ▸ card_quotient_lt_of_card_eq_prime H hHp) rfl (hG.to_quotient H)
        hX.fixedPoints hS₁ with
        ⟨he, hpar⟩ | ⟨r₂, hr₂, hS₂, hpar₂⟩
      · refine Or.inl ⟨(Smith.fixedPointsQuotientEquiv H).symm.isEmpty, fun hp2 => ?_⟩
        have : n = (n - r₁) + r₁ := by omega
        rw [this]
        exact (hpar₁ hp2).add_odd (hpar hp2)
      · refine Or.inr ⟨r₂, hr₂.trans hr₁,
          hS₂.of_homeomorph (fixedPointsQuotientHomeomorph X H), fun hp2 => ?_⟩
        have : n - r₂ = (n - r₁) + (r₁ - r₂) := by omega
        rw [this]
        exact (hpar₁ hp2).add (hpar₂ hp2)

/-- **Theorem III.7.11, disks, by induction on `|G|`** (Bredon, p. 145; the proof of
Theorem III.5.2, p. 130): the statement of `Cech.fixed_isModCohomologyDisk` for all `p`-groups
of order `m`. -/
theorem fixed_isModCohomologyDisk_of_card (m : ℕ) :
    ∀ {G : Type v} [Group G] [Finite G], Nat.card G = m → IsPGroup p G →
    ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
      [ContinuousConstSMul G X], Finitistic X → ∀ {A : Set X}, IsClosed A →
      (∀ g : G, g • A ⊆ A) → ∀ {n : ℕ}, IsModCohomologyDisk p X A n →
      ∃ r ≤ n, IsModCohomologyDisk p (fixedPoints G X) (Subtype.val ⁻¹' A) r ∧
        (p ≠ 2 → Even (n - r)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ _ hm hG X _ _ _ _ _ hX A hAc hA n hD
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · exact ⟨n, le_rfl, hD.of_homeomorph (fixedPointsHomeomorphOfSubsingleton G X).symm rfl,
      fun _ => by simp⟩
  · obtain ⟨H, hHn, hHp⟩ := Smith.exists_normal_subgroup_card_eq_prime hG
    have : Fact (Nat.card H).Prime := hHp ▸ inferInstance
    obtain ⟨h₀, hh₀⟩ := (isCyclic_of_prime_card (p := Nat.card H) rfl).exists_generator
    obtain ⟨r₁, hr₁, hD₁, hpar₁⟩ :=
      prime_fixed_isModCohomologyDisk hHp hh₀ hX hAc (fun h => hA h) hD
    have hA₁ : ∀ q : G ⧸ H, q • (Subtype.val ⁻¹' A : Set (fixedPoints H X)) ⊆
        Subtype.val ⁻¹' A := fun q => by
      induction q using QuotientGroup.induction_on with | H g => ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hA g ⟨x.1, hx, rfl⟩
    obtain ⟨r₂, hr₂, hD₂, hpar₂⟩ := ih _ (hm ▸ card_quotient_lt_of_card_eq_prime H hHp) rfl
      (hG.to_quotient H) hX.fixedPoints (hAc.preimage continuous_subtype_val) hA₁ hD₁
    refine ⟨r₂, hr₂.trans hr₁, hD₂.of_homeomorph (fixedPointsQuotientHomeomorph X H) rfl,
      fun hp2 => ?_⟩
    have : n - r₂ = (n - r₁) + (r₁ - r₂) := by omega
    rw [this]
    exact (hpar₁ hp2).add (hpar₂ hp2)

/-- **Theorem III.7.11, spheres** (Bredon, *Introduction to Compact Transformation Groups*,
p. 145): if a `p`-group `G` acts on a paracompact Hausdorff finitistic space `X` which is a
mod `p` Čech cohomology `n`-sphere, then either `X^G` is empty (the sphere of dimension `−1`)
and `n` is odd if `p` is odd, or `X^G` is a mod `p` Čech cohomology `r`-sphere for some
`0 ≤ r ≤ n`, with `n − r` even if `p` is odd. -/
theorem fixed_isModCohomologySphere {G : Type v} [Group G] [Finite G] (hG : IsPGroup p G)
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : Finitistic X) {n : ℕ} (hS : IsModCohomologySphere p X n) :
    (IsEmpty (fixedPoints G X) ∧ (p ≠ 2 → Odd n)) ∨
      ∃ r ≤ n, IsModCohomologySphere p (fixedPoints G X) r ∧ (p ≠ 2 → Even (n - r)) :=
  fixed_isModCohomologySphere_of_card _ rfl hG hX hS

/-- **Theorem III.7.11, disks** (Bredon, *Introduction to Compact Transformation Groups*,
p. 145): if a `p`-group `G` acts on a paracompact Hausdorff finitistic space `X`, `A ⊆ X` is
closed and invariant and `(X, A)` is a mod `p` Čech cohomology `n`-disk, then `(X^G, A^G)` is a
mod `p` Čech cohomology `r`-disk for some `0 ≤ r ≤ n`, with `n − r` even if `p` is odd. -/
theorem fixed_isModCohomologyDisk {G : Type v} [Group G] [Finite G] (hG : IsPGroup p G)
    {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : Finitistic X) {A : Set X} (hAc : IsClosed A)
    (hA : ∀ g : G, g • A ⊆ A) {n : ℕ} (hD : IsModCohomologyDisk p X A n) :
    ∃ r ≤ n, IsModCohomologyDisk p (fixedPoints G X) (Subtype.val ⁻¹' A) r ∧
      (p ≠ 2 → Even (n - r)) :=
  fixed_isModCohomologyDisk_of_card _ rfl hG hX hAc hA hD

end PGroup

end TopComb.Cech
