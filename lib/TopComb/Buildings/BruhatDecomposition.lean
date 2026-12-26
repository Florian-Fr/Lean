module

public import TauCeti.GroupTheory.TitsSystem.Coxeter
public import TauCeti.GroupTheory.TitsSystem.Bruhat.Uniqueness
public import TauCeti.GroupTheory.TitsSystem.Bruhat.Exchange
public import TauCeti.GroupTheory.TitsSystem.Parabolic.Basic
public import TopComb.Buildings.SolomonTits

/-!
# The building of a group with a Bruhat decomposition

* `TopComb.Building.ofDistComm`: a Weyl distance that is symmetric up to inversion satisfies the
  condition on lengths in the definition of buildings.
* `TopComb.BruhatDecomposition cs P`: a function `pos : G → W` on a group `G` with a subgroup `P`
  that is constant on the double cosets of `P` and satisfies the rule for the multiplication with
  the double cosets of the simple reflections. Each fibre of `pos` is a nonempty union of double
  cosets.
* `TopComb.BruhatDecomposition.SeparatesDoubleCosets`: the condition that the fibres of `pos` are
  single double cosets, so that `pos` is a bijection of the double cosets of `P` with `W`. It holds
  for Tits systems and for the general linear group, and it is not needed for the building.
* `TopComb.BruhatDecomposition.building`: the building with the chambers `g P`, `g : G`, and the
  Weyl distance `δ(g P, h P) = pos (g⁻¹ h)`.
* `TopComb.BruhatDecomposition.parabolic`: the standard parabolic subgroups `P_J` of `G`.
* `TopComb.BruhatDecomposition.nonempty_homeomorph_cosetComplex`: the complex of the building is the
  coset complex of the subgroups `P_{B \ {i}}`.
* `TopComb.BruhatDecomposition.nonempty_homotopyEquiv_sphereWedge_cosetComplex`: **the Solomon–Tits
  theorem**: if `W` is finite with longest element `w₀`, the coset complex is homotopy equivalent to
  a wedge of spheres, one for every coset `g P` with `pos g = w₀`.
* `TopComb.bruhatDecompositionOfTitsSystem`: the Bruhat decomposition of a group with a Tits system
  (a BN-pair), and `TopComb.nonempty_homotopyEquiv_sphereWedge_titsSystem`: the theorem for such a
  group.

## References

* P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Springer, 2008, Chapter 6.
* L. Solomon, *The Steinberg character of a finite group with BN-pair*, in: Theory of Finite Groups
  (Harvard, 1968), Benjamin, 1969, 213–221.
-/

@[expose] public section

open scoped ContinuousMap Pointwise

universe u v w

namespace TopComb

open Coxeter

variable {B : Type v} {W : Type w} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-! ### Symmetric Weyl distances -/

/-- **A criterion for buildings.** If the Weyl distance is symmetric up to inversion, the condition
`δ(c', d) = s i * δ(c, d)` for `δ(c', c) = s i` and `ℓ(δ(c, d)) < ℓ(s i * δ(c, d))` follows from the
other properties. -/
def Building.ofDistComm {C : Type*} (dist : C → C → W)
    (dist_eq_one_iff : ∀ {c d : C}, dist c d = 1 ↔ c = d)
    (dist_comm : ∀ c d, dist d c = (dist c d)⁻¹)
    (dist_eq_or : ∀ {c c' d : C} {i : B}, dist c' c = cs.simple i →
      dist c' d = cs.simple i * dist c d ∨ dist c' d = dist c d)
    (exists_dist : ∀ (c d : C) (i : B), ∃ c', dist c' c = cs.simple i ∧
      dist c' d = cs.simple i * dist c d) : Building cs C where
  dist := dist
  dist_eq_one_iff := dist_eq_one_iff
  dist_eq_or := dist_eq_or
  exists_dist := exists_dist
  dist_of_lt {c c' d i} hc hlt := by
    obtain ⟨n, hn⟩ : ∃ n, cs.length (dist c d) = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing d with
    | _ n ih =>
      by_cases h₁ : dist c d = 1
      · obtain rfl := dist_eq_one_iff.mp h₁
        rw [hc, h₁, mul_one]
      · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one h₁
        have hj := cs.isRightDescent_iff.mp hj
        obtain ⟨e, he, hce⟩ := exists_dist d c j
        have hce : dist c e = dist c d * cs.simple j := by
          rw [dist_comm e c, hce, dist_comm c d, mul_inv_rev, inv_inv, cs.inv_simple]
        have hde : dist d e = cs.simple j := by rw [dist_comm e d, he, cs.inv_simple]
        have hl := cs.length_simple_mul (dist c d) i
        have hr := cs.length_mul_simple (cs.simple i * dist c d) j
        have hie : dist c' e = cs.simple i * dist c e := by
          refine ih _ ?_ ?_ rfl
          · rw [hce]
            omega
          · rw [hce, ← mul_assoc]
            omega
        rcases dist_eq_or (d := d) hc with h | h
        · exact h
        · have h' : dist c' d = dist c' e * cs.simple j ∨ dist c' d = dist c' e := by
            rw [dist_comm d c', dist_comm e c']
            exact (dist_eq_or (d := c') hde).imp
              (fun h => by rw [h, mul_inv_rev, cs.inv_simple]) fun h => by rw [h]
          rcases h' with h' | h'
          · rw [h', hie, hce, mul_assoc, mul_assoc, cs.simple_mul_simple_self, mul_one]
          · have e : cs.simple i * dist c d = dist c e := by
              rw [← h, h', hie, cs.simple_mul_simple_cancel_left]
            rw [e, hce] at hlt
            omega

/-! ### Bruhat decompositions -/

/-- **A Bruhat decomposition** of a group `G` with respect to a subgroup `P` and a Coxeter system
`(W, S)`, in a general form, is a function `pos : G → W` that is constant on the double cosets of
`P`, takes the value `1` exactly on `P`, is compatible with inversion, and satisfies
`pos (g h) ∈ {s i * pos h, pos h}` if `pos g = s i`, where the first value occurs for some `g`.

These are the properties that give a building. They imply that each fibre of `pos` is a nonempty
union of double cosets of `P`, but not that it is a single double coset. In the usual notation
`pos g = w` means that `g` belongs to the double coset `P w P`; this is the case in which different
double cosets have different values, which is the condition
`TopComb.BruhatDecomposition.SeparatesDoubleCosets`. For example, let `G` have order three, let
`P = 1`, and let `W` have order two. The function that is `1` at the neutral element and the simple
reflection at the two other elements satisfies the axioms, and there are three double cosets. -/
structure BruhatDecomposition (cs : CoxeterSystem M W) {G : Type*} [Group G] (P : Subgroup G) where
  /-- The element of the Coxeter group that is assigned to a group element. It depends only on the
  double coset of the group element. -/
  pos : G → W
  pos_eq_one_iff : ∀ {g : G}, pos g = 1 ↔ g ∈ P
  pos_inv : ∀ g : G, pos g⁻¹ = (pos g)⁻¹
  pos_mul_left : ∀ {p : G} (g : G), p ∈ P → pos (p * g) = pos g
  pos_mul_eq_or : ∀ {g : G} (h : G) {i : B}, pos g = cs.simple i →
    pos (g * h) = cs.simple i * pos h ∨ pos (g * h) = pos h
  exists_pos_mul : ∀ (h : G) (i : B), ∃ g, pos g = cs.simple i ∧ pos (g * h) = cs.simple i * pos h

namespace BruhatDecomposition

section Basic

variable {G : Type*} [Group G] {P : Subgroup G} (D : BruhatDecomposition cs P)

theorem pos_mul_right (g : G) {p : G} (hp : p ∈ P) : D.pos (g * p) = D.pos g := by
  rw [← inv_inv (g * p), D.pos_inv, mul_inv_rev, D.pos_mul_left _ (inv_mem hp), D.pos_inv, inv_inv]

theorem pos_eq_of_mem_doubleCoset {g h : G} (hh : h ∈ DoubleCoset.doubleCoset g P P) :
    D.pos h = D.pos g := by
  obtain ⟨p, hp, q, hq, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hh
  rw [D.pos_mul_right _ hq, D.pos_mul_left _ hp]

/-- Every element of the Coxeter group belongs to some double coset. -/
theorem pos_surjective : Function.Surjective D.pos := fun w => by
  induction w using cs.simple_induction_left with
  | one => exact ⟨1, D.pos_eq_one_iff.mpr (one_mem P)⟩
  | mul_simple_left w i ih =>
    obtain ⟨h, rfl⟩ := ih
    obtain ⟨g, -, hg⟩ := D.exists_pos_mul h i
    exact ⟨g * h, hg⟩

/-- **A Bruhat decomposition in the strict sense**: elements of `G` with the same value of `pos` are
in the same double coset of `P`. Then the double cosets of `P` correspond to the elements of the
Coxeter group (`TopComb.BruhatDecomposition.SeparatesDoubleCosets.pos_eq_iff`,
`TopComb.BruhatDecomposition.pos_surjective`). -/
def SeparatesDoubleCosets : Prop :=
  ∀ ⦃g h : G⦄, D.pos g = D.pos h → h ∈ DoubleCoset.doubleCoset g P P

variable {D} in
theorem SeparatesDoubleCosets.pos_eq_iff (hD : D.SeparatesDoubleCosets) {g h : G} :
    D.pos g = D.pos h ↔ h ∈ DoubleCoset.doubleCoset g P P :=
  ⟨fun e => hD e, fun e => (D.pos_eq_of_mem_doubleCoset e).symm⟩

/-- **The building of a group with a Bruhat decomposition**: the chambers are the cosets `g P`, and
the Weyl distance of `g P` and `h P` is `pos (g⁻¹ h)`. -/
def building : Building cs (G ⧸ P) :=
  .ofDistComm
    (fun c d => Quotient.liftOn₂' c d (fun g h => D.pos (g⁻¹ * h)) fun g h g' h' hg hh => by
      rw [QuotientGroup.leftRel_apply] at hg hh
      have : g'⁻¹ * h' = (g⁻¹ * g')⁻¹ * (g⁻¹ * h) * (h⁻¹ * h') := by group
      rw [this, D.pos_mul_right _ hh, D.pos_mul_left _ (inv_mem hg)])
    (fun {c d} => by
      induction c using QuotientGroup.induction_on
      induction d using QuotientGroup.induction_on
      exact D.pos_eq_one_iff.trans QuotientGroup.eq.symm)
    (fun c d => by
      induction c using QuotientGroup.induction_on
      induction d using QuotientGroup.induction_on
      exact (congrArg D.pos (by group)).trans (D.pos_inv _))
    (fun {c c' d i} h => by
      induction c using QuotientGroup.induction_on with | _ g
      induction c' using QuotientGroup.induction_on with | _ g'
      induction d using QuotientGroup.induction_on with | _ x
      have := D.pos_mul_eq_or (g⁻¹ * x) h
      rwa [show g'⁻¹ * g * (g⁻¹ * x) = g'⁻¹ * x by group] at this)
    (fun c d i => by
      induction c using QuotientGroup.induction_on with | _ g
      induction d using QuotientGroup.induction_on with | _ x
      obtain ⟨y, hy, h⟩ := D.exists_pos_mul (g⁻¹ * x) i
      refine ⟨(g * y⁻¹ : G), (congrArg D.pos (by group)).trans hy, ?_⟩
      exact (congrArg D.pos (by group)).trans h)

@[simp]
theorem building_dist (g h : G) : D.building.dist (g : G ⧸ P) (h : G ⧸ P) = D.pos (g⁻¹ * h) := rfl

/-- **The standard parabolic subgroups** of a group with a Bruhat decomposition: `P_J` is the union
of the double cosets that belong to the elements of `W_J`. -/
def parabolic (J : Set B) : Subgroup G where
  carrier := {g | D.pos g ∈ cs.parabolic J}
  one_mem' := by
    rw [Set.mem_ofPred_eq, D.pos_eq_one_iff.mpr (one_mem P)]
    exact one_mem _
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, D.pos_inv]
    exact inv_mem hg
  mul_mem' {g h} hg hh := by
    have := D.building.dist_mem_parabolic_trans (J := J) (c := (g⁻¹ : G)) (d := (1 : G))
      (e := (h : G)) (by simpa using hg) (by simpa using hh)
    simpa using this

theorem mem_parabolic_iff {J : Set B} {g : G} : g ∈ D.parabolic J ↔ D.pos g ∈ cs.parabolic J :=
  Iff.rfl

theorem parabolic_empty : D.parabolic ∅ = P := by
  ext g
  rw [mem_parabolic_iff, cs.parabolic_empty, Subgroup.mem_bot, D.pos_eq_one_iff]

theorem le_parabolic (J : Set B) : P ≤ D.parabolic J := fun g hg => by
  rw [mem_parabolic_iff, D.pos_eq_one_iff.mpr hg]
  exact one_mem _

theorem leftRel_parabolic_iff (J : Set B) (g h : G) :
    QuotientGroup.leftRel (D.parabolic J) g h ↔ D.building.residue J (g : G ⧸ P) (h : G ⧸ P) :=
  QuotientGroup.leftRel_apply

/-- **The complex of the building** of a group with a Bruhat decomposition is the coset complex of
the maximal proper standard parabolic subgroups. -/
theorem nonempty_homeomorph_cosetComplex :
    Nonempty ((cosetComplex fun i => D.parabolic {i}ᶜ).Realization ≃ₜ
      D.building.complex.Realization) := by
  obtain ⟨e⟩ := ChamberSystem.nonempty_homeomorph
    (r := fun i => QuotientGroup.leftRel (D.parabolic {i}ᶜ))
    (r' := fun i => D.building.residue {i}ᶜ) (Equiv.refl B)
    (QuotientGroup.mk_surjective (s := P)) fun i g h => D.leftRel_parabolic_iff {i}ᶜ g h
  exact ⟨(Nerve.realizationHomeomorph _).trans (e.trans (Nerve.realizationHomeomorph _).symm)⟩

end Basic

/-- **The Solomon–Tits theorem** for a group `G` with a Bruhat decomposition with respect to a
finite Coxeter group with `n + 1` simple reflections and longest element `w₀`. The coset complex of
the maximal proper standard parabolic subgroups of `G` is homotopy equivalent to a wedge of
`n`-dimensional spheres, one for each coset `g P` with `pos g = w₀`. -/
theorem nonempty_homotopyEquiv_sphereWedge_cosetComplex [Fintype B] {G : Type (max u v)} [Group G]
    {P : Subgroup G} (D : BruhatDecomposition cs P) {n : ℕ} (hB : Fintype.card B = n + 1) {w₀ : W}
    (hw : cs.IsLongest w₀) :
    Nonempty ((cosetComplex fun i => D.parabolic {i}ᶜ).Realization ≃ₕ
      TopCat.sphereWedge.{max u v}
        fun _ : {c : G ⧸ P // D.building.dist (1 : G) c = w₀} => n) := by
  obtain ⟨e⟩ := D.nonempty_homeomorph_cosetComplex
  obtain ⟨e'⟩ := D.building.nonempty_homotopyEquiv_sphereWedge_of_isLongest.{u, v, w} hB hw (1 : G)
  exact ⟨e.toHomotopyEquiv.trans e'⟩

end BruhatDecomposition

/-! ### Tits systems -/

section TitsSystem

open TauCeti

variable {G : Type*} [Group G] (T : TitsSystem G)

/-- Two elements of a Bruhat cell differ by factors in the subgroup `B`. -/
theorem exists_eq_mul_of_mem_bruhatCell {w : T.WeylGroup} {g h : G} (hg : g ∈ T.bruhatCell w)
    (hh : h ∈ T.bruhatCell w) : ∃ x ∈ T.subgroupB, ∃ y ∈ T.subgroupB, h = x * g * y := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [T.bruhatCell_mk] at hg hh
  rw [← DoubleCoset.doubleCoset_eq_of_mem hg] at hh
  exact DoubleCoset.mem_doubleCoset.mp hh

/-- **The Bruhat decomposition of a group with a Tits system** (a BN-pair). -/
noncomputable def bruhatDecompositionOfTitsSystem :
    BruhatDecomposition T.coxeterSystem T.subgroupB :=
  have key {g : G} {w : T.WeylGroup} (h : g ∈ T.bruhatCell w) :
      (T.existsUnique_mem_bruhatCell g).choose = w :=
    ((T.existsUnique_mem_bruhatCell g).choose_spec.2 w h).symm
  have mem (g : G) : g ∈ T.bruhatCell (T.existsUnique_mem_bruhatCell g).choose :=
    (T.existsUnique_mem_bruhatCell g).choose_spec.1
  { pos := fun g => (T.existsUnique_mem_bruhatCell g).choose
    pos_eq_one_iff := fun {g} => by
      rw [← SetLike.mem_coe, ← T.bruhatCell_one]
      exact ⟨fun h => h ▸ mem g, key⟩
    pos_inv := fun g => key (by
      rw [← T.inv_bruhatCell, Set.inv_mem_inv]
      exact mem g)
    pos_mul_left := fun {p} g hp => key (by
      obtain ⟨n, hn, hg⟩ := T.mem_bruhatCell_iff.mp (mem g)
      obtain ⟨x, hx, y, hy, e⟩ := DoubleCoset.mem_doubleCoset.mp hg
      exact T.mem_bruhatCell_iff.mpr ⟨n, hn, DoubleCoset.mem_doubleCoset.mpr
        ⟨p * x, mul_mem hp hx, y, hy, by rw [e]; group⟩⟩)
    pos_mul_eq_or := fun {g} h {i} hg => by
      rw [T.coxeterSystem_simple] at hg ⊢
      exact (T.bruhatCell_mul_subset_union_of_mem_simple i.2 _
        (Set.mul_mem_mul (hg ▸ mem g) (mem h))).imp key key
    exists_pos_mul := fun h i => by
      rw [T.coxeterSystem_simple]
      obtain ⟨n, -, hn⟩ :=
        T.exists_mem_bruhatCell (i * (T.existsUnique_mem_bruhatCell h).choose)
      obtain ⟨a, ha, z, hz, e⟩ := Set.mem_mul.mp (T.subset_bruhatCell_mul_of_mem_simple i.2 _ hn)
      obtain ⟨x, hx, y, hy, rfl⟩ := exists_eq_mul_of_mem_bruhatCell T (mem h) hz
      refine ⟨a * x, key ?_, key ?_⟩
      · rw [← T.bruhatCell_mul_subgroupB]
        exact Set.mul_mem_mul ha hx
      · rw [show a * x * h = n * y⁻¹ by rw [← e]; group, ← T.bruhatCell_mul_subgroupB]
        exact Set.mul_mem_mul hn (inv_mem hy) }

theorem bruhatDecompositionOfTitsSystem_pos_eq_iff {g : G} {w : T.WeylGroup} :
    (bruhatDecompositionOfTitsSystem T).pos g = w ↔ g ∈ T.bruhatCell w :=
  have h := (T.existsUnique_mem_bruhatCell g).choose_spec
  ⟨fun e => e ▸ h.1, fun hg => (h.2 w hg).symm⟩

/-- In a group with a Tits system the double cosets of `B` correspond to the elements of the Weyl
group. -/
theorem separatesDoubleCosets_bruhatDecompositionOfTitsSystem :
    (bruhatDecompositionOfTitsSystem T).SeparatesDoubleCosets := fun g h e => by
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_eq_mul_of_mem_bruhatCell T
    ((bruhatDecompositionOfTitsSystem_pos_eq_iff T).mp e)
    ((bruhatDecompositionOfTitsSystem_pos_eq_iff T).mp rfl)
  exact DoubleCoset.mem_doubleCoset.mpr ⟨x, hx, y, hy, rfl⟩

/-- The two definitions of the standard parabolic subgroups of a Tits system agree. -/
theorem parabolic_bruhatDecompositionOfTitsSystem (J : Set T.simple) :
    (bruhatDecompositionOfTitsSystem T).parabolic J = T.standardParabolic J := by
  have e : T.coxeterSystem.parabolic J = Subgroup.closure (Subtype.val '' J) := by
    refine le_antisymm (T.coxeterSystem.parabolic_le_iff.mpr fun s hs => ?_)
      ((Subgroup.closure_le _).mpr ?_)
    · rw [T.coxeterSystem_simple]
      exact Subgroup.subset_closure ⟨s, hs, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact T.coxeterSystem_simple s ▸ T.coxeterSystem.simple_mem_parabolic hs
  ext g
  rw [BruhatDecomposition.mem_parabolic_iff, e, T.mem_standardParabolic_iff_of_mem_bruhatCell
    ((bruhatDecompositionOfTitsSystem_pos_eq_iff T).mp rfl)]

/-- **The Solomon–Tits theorem for a group with a Tits system.** Let `G` be a group with a Tits
system with `n + 1` simple reflections and finite Weyl group with longest element `w₀`. The coset
complex of the maximal proper standard parabolic subgroups is homotopy equivalent to a wedge of
`n`-dimensional spheres, one for each coset of `B` in the Bruhat cell of `w₀`. -/
theorem nonempty_homotopyEquiv_sphereWedge_titsSystem {G : Type u} [Group G] (T : TitsSystem G)
    [Fintype T.simple] {n : ℕ} (hB : Fintype.card T.simple = n + 1) {w₀ : T.WeylGroup}
    (hw : T.coxeterSystem.IsLongest w₀) :
    Nonempty ((cosetComplex fun i => T.standardParabolic {i}ᶜ).Realization ≃ₕ
      TopCat.sphereWedge.{u} fun _ : {c : G ⧸ T.subgroupB //
        (bruhatDecompositionOfTitsSystem T).building.dist (1 : G) c = w₀} => n) := by
  have h := (bruhatDecompositionOfTitsSystem T).nonempty_homotopyEquiv_sphereWedge_cosetComplex hB
    hw
  have e : (fun i => (bruhatDecompositionOfTitsSystem T).parabolic {i}ᶜ) =
      fun i => T.standardParabolic {i}ᶜ :=
    funext fun i => parabolic_bruhatDecompositionOfTitsSystem T {i}ᶜ
  rwa [e] at h

end TitsSystem

end TopComb
