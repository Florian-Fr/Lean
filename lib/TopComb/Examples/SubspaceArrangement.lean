module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finite.Perm
public import Mathlib.Order.Setoid.Basic

/-!
# Subspace arrangements and their intersection lattices

Let `A i`, `i ∈ ι`, be linear subspaces of a vector space `V`.

* `TopComb.IntersectionLattice A`: the set of the intersections `⋂ i ∈ I, A i` for all `I ⊆ ι`,
  including `V` for `I = ∅`, ordered by reversed inclusion. It is a complete lattice, with least
  element `V` and greatest element `⋂ i, A i`; joins are intersections.
* `TopComb.braidHyperplane`, `TopComb.braidLatticeOrderIso`: **the intersection lattice of the braid
  arrangement**, which consists of the hyperplanes `x i = x j` for `i < j`, is isomorphic to the
  partition lattice, over every field.
* `TopComb.complexify`, `TopComb.intersectionLatticeComplexifyIso`: a real arrangement and its
  complexification have isomorphic intersection lattices.
* `TopComb.exists_equiv_connectedComponents_braidComplement`: the complement of the real braid
  arrangement in `ℝ^d` has `d!` components, one for each order of the coordinates.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Definition 9.5 and the text
  after it, pp. 131–132.
* M. Goresky, R. MacPherson, *Stratified Morse theory*, Springer, 1988, Part III.
-/

@[expose] public section

open Set

namespace TopComb

section Lattice

variable {ι k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V] (A : ι → Submodule k V)

/-- A family of linear subspaces is a **subspace arrangement** if none of them is contained in
another one. -/
def IsLinearSubspaceArrangement : Prop := ∀ i j, i ≠ j → ¬ A j ≤ A i

/-- The complement `V ∖ ⋃ i, A i` of a family of linear subspaces. -/
def arrangementComplement : Set V := (⋃ i, (A i : Set V))ᶜ

/-- The set of the intersections of the subspaces of a family. The intersection of the empty
subfamily is the whole space. -/
def intersections : Set (Submodule k V) := {K | ∃ I : Set ι, ⨅ i ∈ I, A i = K}

/-- **The intersection lattice** of a family of linear subspaces: the set of the intersections of
the subspaces, ordered by reversed inclusion. -/
abbrev IntersectionLattice : Type _ := (intersections A)ᵒᵈ

variable {A}

theorem mem_arrangementComplement {x : V} : x ∈ arrangementComplement A ↔ ∀ i, x ∉ A i := by
  simp [arrangementComplement]

theorem mem_intersections {K : Submodule k V} :
    K ∈ intersections A ↔ ∃ I : Set ι, ⨅ i ∈ I, A i = K := Iff.rfl

theorem top_mem_intersections : (⊤ : Submodule k V) ∈ intersections A := ⟨∅, by simp⟩

theorem iInf_mem_intersections : ⨅ i, A i ∈ intersections A := ⟨univ, by simp⟩

theorem apply_mem_intersections (i : ι) : A i ∈ intersections A := ⟨{i}, by simp⟩

/-- Intersections of members are members. -/
theorem sInf_mem_intersections {S : Set (Submodule k V)} (hS : S ⊆ intersections A) :
    sInf S ∈ intersections A := by
  refine ⟨{i | ∃ K ∈ S, K ≤ A i}, le_antisymm (le_sInf fun K hK => ?_) ?_⟩
  · obtain ⟨I, rfl⟩ := hS hK
    exact le_iInf₂ fun i hi => iInf₂_le i ⟨_, hK, iInf₂_le i hi⟩
  · exact le_iInf₂ fun i ⟨K, hK, h⟩ => (sInf_le hK).trans h

instance : InfSet (intersections A) :=
  ⟨fun S => ⟨sInf (Subtype.val '' S), sInf_mem_intersections (Subtype.coe_image_subset _ _)⟩⟩

theorem coe_sInf_intersections (S : Set (intersections A)) :
    ((sInf S : intersections A) : Submodule k V) = sInf (Subtype.val '' S) := rfl

/-- The intersections of the subspaces of a family form a complete lattice for the inclusion, and so
does the intersection lattice with the reversed inclusion. -/
instance : CompleteLattice (intersections A) :=
  completeLatticeOfInf _ fun S =>
    ⟨fun K hK => show sInf (Subtype.val '' S) ≤ K.1 from sInf_le (mem_image_of_mem _ hK),
      fun K hK => show K.1 ≤ sInf (Subtype.val '' S) from le_sInf (by
        rintro _ ⟨L, hL, rfl⟩
        exact hK hL)⟩

namespace IntersectionLattice

/-- The element of the intersection lattice given by an intersection of the subspaces. -/
def mk (K : Submodule k V) (hK : K ∈ intersections A) : IntersectionLattice A :=
  OrderDual.toDual ⟨K, hK⟩

/-- The subspace that belongs to an element of the intersection lattice. -/
def toSubmodule (x : IntersectionLattice A) : Submodule k V := (OrderDual.ofDual x).1

@[simp] theorem toSubmodule_mk (K : Submodule k V) (hK : K ∈ intersections A) :
    toSubmodule (mk K hK) = K := rfl

theorem toSubmodule_injective : Function.Injective (toSubmodule (A := A)) := fun _ _ h =>
  congrArg OrderDual.toDual (Subtype.ext h)

/-- The order is the reversed inclusion. -/
theorem le_iff {x y : IntersectionLattice A} : x ≤ y ↔ y.toSubmodule ≤ x.toSubmodule := Iff.rfl

/-- The least element is the whole space. -/
theorem toSubmodule_bot : toSubmodule (⊥ : IntersectionLattice A) = ⊤ :=
  top_le_iff.1 (le_iff.1 (bot_le (a := mk (A := A) ⊤ top_mem_intersections)))

/-- The greatest element is the intersection of all subspaces. -/
theorem toSubmodule_top : toSubmodule (⊤ : IntersectionLattice A) = ⨅ i, A i := by
  refine le_antisymm (le_iff.1 (le_top (a := mk (A := A) _ iInf_mem_intersections))) ?_
  obtain ⟨I, hI⟩ := (OrderDual.ofDual (⊤ : IntersectionLattice A)).2
  exact (le_iInf₂ fun i _ => iInf_le A i).trans hI.le

/-- The join of two elements is the intersection of the subspaces. -/
theorem toSubmodule_sup (x y : IntersectionLattice A) :
    (x ⊔ y).toSubmodule = x.toSubmodule ⊓ y.toSubmodule := by
  refine le_antisymm (le_inf (le_iff.1 le_sup_left) (le_iff.1 le_sup_right)) ?_
  have h : x.toSubmodule ⊓ y.toSubmodule ∈ intersections A := by
    rw [← sInf_pair]
    refine sInf_mem_intersections ?_
    rintro K (rfl | rfl)
    exacts [(OrderDual.ofDual x).2, (OrderDual.ofDual y).2]
  exact le_iff.1 (sup_le (c := mk _ h) (le_iff.2 inf_le_left) (le_iff.2 inf_le_right))

instance [Finite ι] : Finite (IntersectionLattice A) := by
  have : Finite (intersections A) := finite_range fun I : Set ι => ⨅ i ∈ I, A i
  exact Finite.of_equiv (intersections A) OrderDual.toDual

end IntersectionLattice

end Lattice

/-! ### The braid arrangement -/

section Braid

variable (k : Type*) [Field k] (ι : Type*)

/-- The hyperplane `x i = x j` in `k^ι`. -/
def braidHyperplane (i j : ι) : Submodule k (ι → k) where
  carrier := {x | x i = x j}
  add_mem' := fun ha hb => congrArg₂ (· + ·) ha hb
  zero_mem' := rfl
  smul_mem' := fun c _ hx => congrArg (c * ·) hx

variable {k ι} in
@[simp] theorem mem_braidHyperplane {i j : ι} {x : ι → k} :
    x ∈ braidHyperplane k ι i j ↔ x i = x j := Iff.rfl

/-- **The braid arrangement** in `k^ι`: the hyperplanes `x i = x j` for `i < j`. -/
def braidArrangement [LinearOrder ι] : {p : ι × ι // p.1 < p.2} → Submodule k (ι → k) :=
  fun p => braidHyperplane k ι p.1.1 p.1.2

variable {ι}

/-- The subspace of the vectors whose coordinates are constant on the classes of a partition. -/
def braidSubspace (s : Setoid ι) : Submodule k (ι → k) where
  carrier := {x | ∀ i j, s i j → x i = x j}
  add_mem' := fun ha hb i j h => congrArg₂ (· + ·) (ha i j h) (hb i j h)
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ hx i j h => congrArg (c * ·) (hx i j h)

variable {k}

theorem mem_braidSubspace {s : Setoid ι} {x : ι → k} :
    x ∈ braidSubspace k s ↔ ∀ i j, s i j → x i = x j := Iff.rfl

/-- A partition is finer than another one if and only if its subspace is larger. -/
theorem braidSubspace_le_iff {s t : Setoid ι} :
    braidSubspace k t ≤ braidSubspace k s ↔ s ≤ t := by
  classical
  refine ⟨fun h i j hij => ?_, fun h x hx i j hij => hx i j (h hij)⟩
  have hx : (fun l => if t i l then (1 : k) else 0) ∈ braidSubspace k t := by
    intro a b hab
    have : t i a ↔ t i b := ⟨fun h => t.trans' h hab, fun h => t.trans' h (t.symm' hab)⟩
    simp [this]
  have := h hx i j hij
  rw [ite_eq_left (t.refl' i)] at this
  by_contra hn
  rw [ite_eq_right hn] at this
  exact one_ne_zero this

variable [LinearOrder ι]

/-- The different hyperplanes of the braid arrangement do not contain each other. -/
theorem isLinearSubspaceArrangement_braidArrangement :
    IsLinearSubspaceArrangement (braidArrangement k ι) := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ hne h
  have key : ∀ i, i ≠ c → i ≠ d → (Pi.single i 1 : ι → k) ∈ braidHyperplane k ι c d := by
    intro i hc hd
    rw [mem_braidHyperplane, Pi.single_eq_of_ne hc.symm, Pi.single_eq_of_ne hd.symm]
  have ha : a = c ∨ a = d := by
    by_contra! hn
    have : (Pi.single a 1 : ι → k) a = (Pi.single a 1 : ι → k) b := h (key a hn.1 hn.2)
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (ne_of_gt hab)] at this
    exact one_ne_zero this
  have hb : b = c ∨ b = d := by
    by_contra! hn
    have : (Pi.single b 1 : ι → k) a = (Pi.single b 1 : ι → k) b := h (key b hn.1 hn.2)
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (ne_of_lt hab)] at this
    exact zero_ne_one this
  dsimp only at hab hcd
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact lt_irrefl _ hab
  · exact hne rfl
  · exact lt_asymm hab hcd
  · exact lt_irrefl _ hab

/-- The subspaces of partitions are intersections of braid hyperplanes. -/
theorem iInf_braidArrangement (s : Setoid ι) :
    ⨅ p ∈ {p : {p : ι × ι // p.1 < p.2} | s p.1.1 p.1.2}, braidArrangement k ι p =
      braidSubspace k s := by
  ext x
  simp only [Submodule.mem_iInf, mem_braidSubspace]
  refine ⟨fun h i j hij => ?_, fun h p hp => h _ _ hp⟩
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact h ⟨(i, j), hlt⟩ hij
  · rfl
  · exact (h ⟨(j, i), hlt⟩ (s.symm' hij)).symm

/-- Every intersection of braid hyperplanes is the subspace of a partition. -/
theorem mem_intersections_braidArrangement {K : Submodule k (ι → k)} :
    K ∈ intersections (braidArrangement k ι) ↔ ∃ s : Setoid ι, braidSubspace k s = K := by
  refine ⟨?_, fun ⟨s, hs⟩ => ⟨_, (iInf_braidArrangement s).trans hs⟩⟩
  rintro ⟨I, rfl⟩
  refine ⟨sInf {s | ∀ p ∈ I, s p.1.1 p.1.2}, le_antisymm ?_ ?_⟩
  · exact le_iInf₂ fun p hp x hx => hx _ _ fun s hs => hs p hp
  · intro x hx i j hij
    simp only [Submodule.mem_iInf] at hx
    exact hij (Setoid.ker x) hx

variable (k ι) in
/-- **The intersection lattice of the braid arrangement is the partition lattice**, over every
field. A partition corresponds to the subspace of the vectors whose coordinates are constant on its
blocks. -/
noncomputable def braidLatticeOrderIso :
    Setoid ι ≃o IntersectionLattice (braidArrangement k ι) :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun s => IntersectionLattice.mk (braidSubspace k s)
        (mem_intersections_braidArrangement.2 ⟨s, rfl⟩))
      fun _ _ => braidSubspace_le_iff)
    fun x => by
      obtain ⟨s, hs⟩ := mem_intersections_braidArrangement.1 (OrderDual.ofDual x).2
      exact ⟨s, IntersectionLattice.toSubmodule_injective hs⟩

@[simp] theorem toSubmodule_braidLatticeOrderIso (s : Setoid ι) :
    (braidLatticeOrderIso k ι s).toSubmodule = braidSubspace k s := rfl

theorem mem_arrangementComplement_braidArrangement {x : ι → k} :
    x ∈ arrangementComplement (braidArrangement k ι) ↔ Function.Injective x := by
  rw [mem_arrangementComplement]
  refine ⟨fun h i j hij => ?_, fun h p hp => p.2.ne (h hp)⟩
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact (h ⟨(i, j), hlt⟩ hij).elim
  · rfl
  · exact (h ⟨(j, i), hlt⟩ hij.symm).elim

end Braid

/-! ### Complexification -/

section Complexify

variable {ι : Type*}

/-- **The complexification** of a real linear subspace `K` of `ℝ^ι`: the vectors in `ℂ^ι` whose real
and imaginary parts belong to `K`. -/
def complexify (K : Submodule ℝ (ι → ℝ)) : Submodule ℂ (ι → ℂ) where
  carrier := {z | (fun i => (z i).re) ∈ K ∧ (fun i => (z i).im) ∈ K}
  add_mem' := fun ha hb => ⟨K.add_mem ha.1 hb.1, K.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨K.zero_mem, K.zero_mem⟩
  smul_mem' := fun c z hz => by
    constructor
    · have := K.sub_mem (K.smul_mem c.re hz.1) (K.smul_mem c.im hz.2)
      convert this using 2
      exact Complex.mul_re _ _
    · have := K.add_mem (K.smul_mem c.re hz.2) (K.smul_mem c.im hz.1)
      convert this using 2
      exact Complex.mul_im _ _

theorem mem_complexify {K : Submodule ℝ (ι → ℝ)} {z : ι → ℂ} :
    z ∈ complexify K ↔ (fun i => (z i).re) ∈ K ∧ (fun i => (z i).im) ∈ K := Iff.rfl

theorem complexify_le_iff {K L : Submodule ℝ (ι → ℝ)} : complexify K ≤ complexify L ↔ K ≤ L := by
  refine ⟨fun h x hx => ?_, fun h z hz => ⟨h hz.1, h hz.2⟩⟩
  have : (fun i => (x i : ℂ)) ∈ complexify K := ⟨hx, K.zero_mem⟩
  simpa using (h this).1

theorem complexify_iInf {κ : Sort*} (K : κ → Submodule ℝ (ι → ℝ)) :
    complexify (⨅ j, K j) = ⨅ j, complexify (K j) := by
  ext z
  simp only [mem_complexify, Submodule.mem_iInf, forall_and]

/-- **A real arrangement and its complexification have isomorphic intersection lattices.** -/
noncomputable def intersectionLatticeComplexifyIso {κ : Type*} (A : κ → Submodule ℝ (ι → ℝ)) :
    IntersectionLattice A ≃o IntersectionLattice fun j => complexify (A j) :=
  have h : ∀ I : Set κ, ⨅ j ∈ I, complexify (A j) = complexify (⨅ j ∈ I, A j) := fun I => by
    simp only [complexify_iInf]
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun x => IntersectionLattice.mk (complexify x.toSubmodule) (by
        obtain ⟨I, hI⟩ := (OrderDual.ofDual x).2
        exact ⟨I, (h I).trans (congrArg complexify hI)⟩))
      fun _ _ => complexify_le_iff)
    fun x => by
      obtain ⟨I, hI⟩ := (OrderDual.ofDual x).2
      exact ⟨IntersectionLattice.mk _ ⟨I, rfl⟩,
        IntersectionLattice.toSubmodule_injective ((h I).symm.trans hI)⟩

@[simp] theorem toSubmodule_intersectionLatticeComplexifyIso {κ : Type*}
    (A : κ → Submodule ℝ (ι → ℝ)) (x : IntersectionLattice A) :
    (intersectionLatticeComplexifyIso A x).toSubmodule = complexify x.toSubmodule := rfl

/-- The complex braid arrangement is the complexification of the real one. -/
theorem complexify_braidArrangement [LinearOrder ι] (p : {p : ι × ι // p.1 < p.2}) :
    complexify (braidArrangement ℝ ι p) = braidArrangement ℂ ι p := by
  ext z
  exact Complex.ext_iff.symm

end Complexify

/-! ### The components of the complement of the real braid arrangement -/

section Components

variable {d : ℕ}

/-- The vectors whose coordinates are in the order given by a permutation. -/
def braidChamber (σ : Equiv.Perm (Fin d)) : Set (Fin d → ℝ) := {x | StrictMono (x ∘ σ)}

theorem convex_braidChamber (σ : Equiv.Perm (Fin d)) : Convex ℝ (braidChamber σ) := by
  intro x hx y hy a b ha hb hab i j hij
  have h1 := hx hij
  have h2 := hy hij
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    linarith
  · nlinarith [mul_lt_mul_of_pos_left h1 ha, mul_le_mul_of_nonneg_left h2.le hb]

theorem isOpen_braidChamber (σ : Equiv.Perm (Fin d)) : IsOpen (braidChamber σ) := by
  have : braidChamber σ = ⋂ i, ⋂ j, ⋂ (_ : i < j), {x : Fin d → ℝ | x (σ i) < x (σ j)} := by
    ext x
    simp [braidChamber, StrictMono]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply _) (continuous_apply _)

theorem nonempty_braidChamber (σ : Equiv.Perm (Fin d)) : (braidChamber σ).Nonempty :=
  ⟨fun i => ((σ.symm i : ℕ) : ℝ), fun i j hij => by simpa using hij⟩

/-- A vector with different coordinates lies in the chamber of exactly one permutation. -/
theorem mem_braidChamber_iff {x : Fin d → ℝ} (hx : Function.Injective x)
    {σ : Equiv.Perm (Fin d)} : x ∈ braidChamber σ ↔ σ = Tuple.sort x := by
  constructor
  · intro h
    exact Tuple.eq_sort_iff.2 ⟨h.monotone, fun i j _ he => (congrArg σ (h.injective he)).le⟩
  · rintro rfl
    exact (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)

/-- **The braid arrangement cuts `ℝ^d` into `d!` pieces**, which are indexed by the orders of the
coordinates: the components of the complement correspond to the permutations, and the component of
`x` corresponds to the permutation `σ` with `x (σ 0) < x (σ 1) < ⋯`. -/
theorem exists_equiv_connectedComponents_braidComplement (d : ℕ) :
    ∃ e : ConnectedComponents (arrangementComplement (braidArrangement ℝ (Fin d))) ≃
        Equiv.Perm (Fin d),
      ∀ x, (x : Fin d → ℝ) ∈ braidChamber (e (ConnectedComponents.mk x)) := by
  have hinj : ∀ x : arrangementComplement (braidArrangement ℝ (Fin d)),
      Function.Injective (x : Fin d → ℝ) := fun x =>
    mem_arrangementComplement_braidArrangement.1 x.2
  let f : arrangementComplement (braidArrangement ℝ (Fin d)) → Equiv.Perm (Fin d) :=
    fun x => Tuple.sort x.1
  have hf : ∀ x σ, f x = σ ↔ x.1 ∈ braidChamber σ := fun x σ =>
    eq_comm.trans (mem_braidChamber_iff (hinj x)).symm
  let _ : TopologicalSpace (Equiv.Perm (Fin d)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin d)) := ⟨rfl⟩
  have hcont : Continuous f := by
    refine continuous_discrete_rng.2 fun σ => ?_
    have : f ⁻¹' {σ} = Subtype.val ⁻¹' braidChamber σ := by
      ext x
      exact hf x σ
    rw [this]
    exact (isOpen_braidChamber σ).preimage continuous_subtype_val
  refine ⟨Equiv.ofBijective hcont.connectedComponentsLift ⟨?_, fun σ => ?_⟩, fun x => ?_⟩
  · intro a b hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    rw [hcont.connectedComponentsLift_apply_coe, hcont.connectedComponentsLift_apply_coe] at hab
    have hsub : braidChamber (f x) ⊆ arrangementComplement (braidArrangement ℝ (Fin d)) := by
      intro z hz
      rw [mem_arrangementComplement_braidArrangement]
      exact (Function.Injective.of_comp_iff' z (f x).bijective).1 hz.injective
    have hpre : IsPreconnected (Subtype.val ⁻¹' braidChamber (f x) :
        Set (arrangementComplement (braidArrangement ℝ (Fin d)))) := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
      exact (convex_braidChamber _).isPreconnected
    exact ConnectedComponents.coe_eq_coe'.2
      (hpre.subset_connectedComponent ((hf y _).1 hab.symm) ((hf x _).1 rfl))
  · obtain ⟨x, hx⟩ := nonempty_braidChamber σ
    have hxi : Function.Injective x :=
      (Function.Injective.of_comp_iff' x σ.bijective).1 hx.injective
    refine ⟨ConnectedComponents.mk
      ⟨x, mem_arrangementComplement_braidArrangement.2 hxi⟩, ?_⟩
    exact (hf _ σ).2 hx
  · exact (hf x _).1 rfl

/-- The complement of the real braid arrangement in `ℝ^d` has `d!` components. -/
theorem natCard_connectedComponents_braidComplement (d : ℕ) :
    Nat.card (ConnectedComponents (arrangementComplement (braidArrangement ℝ (Fin d)))) =
      d.factorial := by
  obtain ⟨e, -⟩ := exists_equiv_connectedComponents_braidComplement d
  rw [Nat.card_congr e, Nat.card_perm, Nat.card_fin]

end Components

end TopComb
