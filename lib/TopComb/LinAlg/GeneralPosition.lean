module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RepresentationTheory.Basic

@[expose] public section

/-!
# Equivariant general position (Blueprint (`papers/2612.02152/docs/blueprint.md`) §5)

* Lemma 5.1: a vector space over an infinite field is not a finite union of proper subspaces
  (`exists_forall_notMem_of_ne_top`, a wrapper around Mathlib).
* Lemma 5.2: extending a family that is independent modulo `L` by a vector outside
  `L ⊔ span (family)` keeps it independent modulo `L` (`linearIndependent_mkQ_option`,
  `linearIndepOn_mkQ_insert`).
* Lemma 5.3: equivariant general position (`exists_equivariant_linearIndepOn_mkQ`), with a
  variant where the action on the index set is only free on an invariant subset `U₀` and the
  values lie in an invariant subspace `W` (`exists_equivariant_linearIndepOn_mkQ_in_subspace`),
  and the specialization to `𝔖_r` permuting coordinates
  (`exists_perm_equivariant_linearIndepOn_mkQ`).

The group acts on the index set `U` by a `MulAction`, and on the vector space `V` by a
representation `ρ : Representation K Γ V` (i.e. `Γ →* (V →ₗ[K] V)`).

Independence of `(f u)_{u ∈ c}` modulo `L` is phrased as
`LinearIndepOn K (fun u => L.mkQ (f u)) ↑c`; `coeff_eq_zero_of_linearIndepOn_mkQ` unpacks it.

Compared to the blueprint proof of Lemma 5.3, the induction hypothesis is strengthened: after
treating a set of orbits we ask that `f (c ∩ (treated orbits))` is independent modulo `L` for
*every* pair `(c, L)`, not only for those with `c` inside the treated orbits. This is needed
because `c' = c \ {γ_c u_{j+1}}` need not itself occur in the family `𝒞`.
-/

noncomputable section

open Module Submodule Set

namespace TopComb

variable {K : Type*} [Field K]

/-! ### Lemma 5.1 -/

/-- **Lemma 5.1.** A vector space over an infinite field is not a finite union of proper
subspaces. -/
theorem exists_forall_notMem_of_ne_top [Infinite K] {V ι : Type*} [AddCommGroup V] [Module K V]
    [Finite ι] (H : ι → Submodule K V) (hH : ∀ i, H i ≠ ⊤) : ∃ v, ∀ i, v ∉ H i :=
  Submodule.exists_forall_notMem_of_forall_ne_top H hH

/-! ### Lemma 5.2 -/

section Lemma52

variable {V ι : Type*} [AddCommGroup V] [Module K V]

/-- Membership in the span of a family in `V ⧸ L` is membership in `L ⊔ span` upstairs. -/
theorem mkQ_mem_span_image_iff (L : Submodule K V) (s : Set V) (x : V) :
    L.mkQ x ∈ span K (L.mkQ '' s) ↔ x ∈ L ⊔ span K s := by
  rw [← Submodule.map_span, ← Submodule.comap_map_mkQ, Submodule.mem_comap]

/-- **Lemma 5.2** (family version). If `(v u)` is linearly independent modulo `L` and
`w ∉ L ⊔ span (range v)`, then `(v u)` together with `w` is linearly independent modulo `L`. -/
theorem linearIndependent_mkQ_option {L : Submodule K V} {v : ι → V} {w : V}
    (hv : LinearIndependent K (L.mkQ ∘ v)) (hw : w ∉ L ⊔ span K (range v)) :
    LinearIndependent K (L.mkQ ∘ fun o => Option.casesOn' o w v) := by
  have h : L.mkQ w ∉ span K (range (L.mkQ ∘ v)) := by
    rwa [range_comp, mkQ_mem_span_image_iff]
  convert hv.option h using 1
  funext o
  cases o <;> rfl

/-- **Lemma 5.2** (set version). -/
theorem linearIndepOn_mkQ_insert {L : Submodule K V} {f : ι → V} {s : Set ι} {a : ι}
    (hs : LinearIndepOn K (fun u => L.mkQ (f u)) s) (ha : f a ∉ L ⊔ span K (f '' s)) :
    LinearIndepOn K (fun u => L.mkQ (f u)) (insert a s) := by
  refine hs.insert ?_
  have h : (fun u => L.mkQ (f u)) '' s = L.mkQ '' (f '' s) := (image_image _ _ _).symm
  rwa [h, mkQ_mem_span_image_iff]

/-- Independence modulo `L`, unpacked: a linear combination of the `f u`, `u ∈ c`, that lies in
`L` has all coefficients zero. -/
theorem coeff_eq_zero_of_linearIndepOn_mkQ {L : Submodule K V} {f : ι → V} {c : Finset ι}
    (h : LinearIndepOn K (fun u => L.mkQ (f u)) (c : Set ι)) {a : ι → K}
    (ha : ∑ u ∈ c, a u • f u ∈ L) : ∀ u ∈ c, a u = 0 := by
  refine linearIndepOn_finset_iff.mp h a ?_
  have h0 : L.mkQ (∑ u ∈ c, a u • f u) = 0 := (Submodule.Quotient.mk_eq_zero L).2 ha
  simpa [map_sum] using h0

end Lemma52

/-! ### Extending a map equivariantly from one orbit -/

namespace GeneralPosition

section OrbitUpdate

variable {Γ U V : Type*} [Group Γ] [MulAction Γ U] [AddCommGroup V] [Module K V]

/-- If `a` has trivial stabilizer, then `g ↦ g • a` is injective. -/
theorem smul_left_cancel_of_free {a : U} (ha : ∀ g : Γ, g • a = a → g = 1) {g h : Γ}
    (hgh : g • a = h • a) : g = h := by
  have : (h⁻¹ * g) • a = a := by rw [mul_smul, hgh, inv_smul_smul]
  exact (inv_mul_eq_one.mp (ha _ this)).symm

open Classical in
/-- Replace `f` on the orbit of `a` by the equivariant map `g • a ↦ ρ g v`. -/
def orbitUpdate (ρ : Representation K Γ V) (f : U → V) (a : U) (v : V) : U → V := fun u =>
  if h : ∃ g : Γ, g • a = u then ρ h.choose v else f u

/-- `orbitUpdate ρ f a v` sends `g • a` to `ρ g v` (`a` with trivial stabilizer). -/
theorem orbitUpdate_smul_self (ρ : Representation K Γ V) (f : U → V) {a : U}
    (ha : ∀ g : Γ, g • a = a → g = 1) (v : V) (g : Γ) :
    orbitUpdate ρ f a v (g • a) = ρ g v := by
  have h : ∃ k : Γ, k • a = g • a := ⟨g, rfl⟩
  rw [orbitUpdate, dite_eq_left h, smul_left_cancel_of_free ha h.choose_spec]

/-- Off the orbit of `a`, `orbitUpdate ρ f a v` agrees with `f`. -/
theorem orbitUpdate_of_forall_ne (ρ : Representation K Γ V) (f : U → V) {a : U} (v : V)
    {u : U} (hu : ∀ g : Γ, g • a ≠ u) : orbitUpdate ρ f a v u = f u := by
  rw [orbitUpdate, dite_eq_right (by simpa using hu)]

/-- Updating an equivariant map on a free orbit keeps it equivariant. -/
theorem orbitUpdate_equivariant (ρ : Representation K Γ V) {f : U → V}
    (hf : ∀ (g : Γ) u, f (g • u) = ρ g (f u)) {a : U} (ha : ∀ g : Γ, g • a = a → g = 1)
    (v : V) (g : Γ) (u : U) :
    orbitUpdate ρ f a v (g • u) = ρ g (orbitUpdate ρ f a v u) := by
  by_cases h : ∃ k : Γ, k • a = u
  · obtain ⟨k, rfl⟩ := h
    rw [← mul_smul, orbitUpdate_smul_self ρ f ha, orbitUpdate_smul_self ρ f ha, map_mul,
      mul_apply_eq_comp]
  · have h' : ∀ k : Γ, k • a ≠ g • u := by
      intro k hk
      exact h ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul]⟩
    rw [orbitUpdate_of_forall_ne ρ f v h', orbitUpdate_of_forall_ne ρ f v (by simpa using h), hf]

end OrbitUpdate

end GeneralPosition

/-! ### Lemma 5.3 -/

section Lemma53

open GeneralPosition

variable [Infinite K] {Γ U V ι : Type*} [Group Γ] [MulAction Γ U] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- **Lemma 5.3** (equivariant general position), general form. Let `Γ` act on `U`, freely on
an invariant subset `U₀`, and linearly on `V` via `ρ`, preserving a subspace `W`. Let
`(c i, L i)` be a finite family with `c i ⊆ U₀` meeting every orbit at most once and
`|c i| + dim L i ≤ dim W`. Then there is an equivariant `f : U → V` with values in `W`,
vanishing off `U₀`, such that each `(f u)_{u ∈ c i}` is linearly independent modulo `L i`. -/
theorem exists_equivariant_linearIndepOn_mkQ_in_subspace (ρ : Representation K Γ V)
    (W : Submodule K V) (hW : ∀ (g : Γ), ∀ v ∈ W, ρ g v ∈ W)
    (U₀ : Set U) (hU₀ : ∀ (g : Γ), ∀ u ∈ U₀, g • u ∈ U₀)
    (hfree : ∀ (g : Γ), ∀ u ∈ U₀, g • u = u → g = 1)
    [Finite ι] (c : ι → Finset U) (L : ι → Submodule K V) (hcU₀ : ∀ i, (c i : Set U) ⊆ U₀)
    (horb : ∀ i, ∀ u ∈ c i, ∀ g : Γ, g • u ∈ c i → g • u = u)
    (hdim : ∀ i, (c i).card + finrank K (L i) ≤ finrank K W) :
    ∃ f : U → V, (∀ (g : Γ) u, f (g • u) = ρ g (f u)) ∧ (∀ u, f u ∈ W) ∧
      (∀ u ∉ U₀, f u = 0) ∧ ∀ i, LinearIndepOn K (fun u => (L i).mkQ (f u)) (c i : Set U) := by
  classical
  have := Fintype.ofFinite ι
  -- Induction over a finite set `S ⊆ U₀` of points whose orbits have been treated.
  have key : ∀ S : Finset U, (S : Set U) ⊆ U₀ → ∃ f : U → V,
      (∀ (g : Γ) u, f (g • u) = ρ g (f u)) ∧ (∀ u, f u ∈ W) ∧ (∀ u ∉ U₀, f u = 0) ∧
      ∀ i, LinearIndepOn K (fun u => (L i).mkQ (f u))
        ((c i).filter fun u => ∃ s ∈ S, ∃ g : Γ, g • s = u : Finset U) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨0, fun g u => by simp, fun u => W.zero_mem, fun u _ => rfl, fun i => ?_⟩
      simp
    | insert a S haS ih =>
      intro hS
      have haU₀ : a ∈ U₀ := hS (by simp)
      obtain ⟨f, hfeq, hfW, hf0, hfind⟩ := ih (fun x hx => hS (by simp [hx]))
      by_cases ha : ∃ s ∈ S, ∃ g : Γ, g • s = a
      · -- `a` lies in an orbit that was already treated.
        refine ⟨f, hfeq, hfW, hf0, fun i => (hfind i).mono ?_⟩
        intro u hu
        simp only [Finset.coe_filter, Finset.mem_insert, exists_eq_or_imp, mem_ofPred_eq] at hu ⊢
        refine ⟨hu.1, ?_⟩
        rcases hu.2 with ⟨g, rfl⟩ | h
        · obtain ⟨s, hs, k, rfl⟩ := ha
          exact ⟨s, hs, g * k, mul_smul _ _ _⟩
        · exact h
      -- A new orbit: choose `f a` generically.
      have ha' : ∀ s ∈ S, ∀ g : Γ, g • s ≠ a := by
        intro s hs g hg; exact ha ⟨s, hs, g, hg⟩
      have hnot : ∀ u, (∃ s ∈ S, ∃ g : Γ, g • s = u) → ∀ k : Γ, k • a ≠ u := by
        rintro u ⟨s, hs, g, rfl⟩ k hk
        exact ha' s hs (k⁻¹ * g) (by rw [mul_smul, ← hk, inv_smul_smul])
      let D : ι → Finset U := fun i => (c i).filter fun u => ∃ s ∈ S, ∃ g : Γ, g • s = u
      let J := {i : ι // ∃ g : Γ, g • a ∈ c i}
      let γ : J → Γ := fun j => j.2.choose
      have hγ : ∀ j : J, γ j • a ∈ c j.1 := fun j => j.2.choose_spec
      let M : J → Submodule K V := fun j => L j.1 ⊔ span K (f '' (D j.1 : Set U))
      let H : J → Submodule K W := fun j => ((M j).map (ρ (γ j)⁻¹)).comap W.subtype
      have hH : ∀ j, H j ≠ ⊤ := by
        intro j hj
        have hle : W ≤ (M j).map (ρ (γ j)⁻¹) := by
          intro x hx
          have hx' : (⟨x, hx⟩ : W) ∈ H j := hj ▸ Submodule.mem_top
          exact hx'
        have hcard : (D j.1).card < (c j.1).card := by
          refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨γ j • a, hγ j, ?_⟩)
          intro h
          exact hnot _ h (γ j) rfl
        have h1 := Submodule.finrank_mono hle
        have h2 := Submodule.finrank_map_le (ρ (γ j)⁻¹) (M j)
        have h3 := Submodule.finrank_add_le_finrank_add_finrank (L j.1)
          (span K (f '' (D j.1 : Set U)))
        have h4 : finrank K (span K (f '' (D j.1 : Set U))) ≤ (D j.1).card := by
          rw [← Finset.coe_image]
          exact (finrank_span_finset_le_card _).trans Finset.card_image_le
        have h5 := hdim j.1
        simp only [M] at h1 h2
        omega
      obtain ⟨w, hw⟩ := exists_forall_notMem_of_ne_top H hH
      have hw' : ∀ j : J, ρ (γ j) w ∉ M j := by
        intro j hj
        apply hw j
        show (w : V) ∈ (M j).map (ρ (γ j)⁻¹)
        have := Submodule.mem_map_of_mem (f := ρ (γ j)⁻¹) hj
        rwa [Representation.inv_self_apply] at this
      set f' := orbitUpdate ρ f a (w : V) with hf'
      have hfreea : ∀ g : Γ, g • a = a → g = 1 := fun g => hfree g a haU₀
      have heq : ∀ i, EqOn (fun u => (L i).mkQ (f u)) (fun u => (L i).mkQ (f' u))
          (D i : Set U) := by
        intro i u hu
        simp only [D, Finset.coe_filter, mem_ofPred_eq] at hu
        simp only [hf', orbitUpdate_of_forall_ne ρ f _ (hnot u hu.2)]
      refine ⟨f', orbitUpdate_equivariant ρ hfeq hfreea _, ?_, ?_, ?_⟩
      · intro u
        by_cases h : ∃ k : Γ, k • a = u
        · obtain ⟨k, rfl⟩ := h
          rw [hf', orbitUpdate_smul_self ρ f hfreea]
          exact hW k _ w.2
        · rw [hf', orbitUpdate_of_forall_ne ρ f _ (by simpa using h)]
          exact hfW u
      · intro u hu
        have h : ∀ k : Γ, k • a ≠ u := fun k hk => hu (hk ▸ hU₀ k a haU₀)
        rw [hf', orbitUpdate_of_forall_ne ρ f _ h]
        exact hf0 u hu
      · intro i
        by_cases hi : ∃ g : Γ, g • a ∈ c i
        · let j : J := ⟨i, hi⟩
          have hsub : (((c i).filter fun u => ∃ s ∈ insert a S, ∃ g : Γ, g • s = u : Finset U) :
              Set U) ⊆ insert (γ j • a) (D i : Set U) := by
            intro u hu
            simp only [D, Finset.coe_filter, Finset.mem_insert, exists_eq_or_imp,
              mem_ofPred_eq, mem_insert_iff] at hu ⊢
            rcases hu with ⟨hu, ⟨k, rfl⟩ | h⟩
            · left
              have hk : (k * (γ j)⁻¹) • (γ j • a) = k • a := by
                rw [mul_smul, inv_smul_smul]
              rw [← hk]
              exact horb i _ (hγ j) _ (hk ▸ hu)
            · exact Or.inr ⟨hu, h⟩
          refine LinearIndepOn.mono ?_ hsub
          refine linearIndepOn_mkQ_insert (LinearIndepOn.congr (hfind i) (heq i)) ?_
          rw [hf', orbitUpdate_smul_self ρ f hfreea]
          have himg : f' '' (D i : Set U) = f '' (D i : Set U) := by
            refine image_congr fun u hu => ?_
            simp only [D, Finset.coe_filter, mem_ofPred_eq] at hu
            rw [hf', orbitUpdate_of_forall_ne ρ f _ (hnot u hu.2)]
          rw [← hf', himg]
          exact hw' j
        · refine LinearIndepOn.mono ((hfind i).congr (heq i)) ?_
          intro u hu
          simp only [Finset.coe_filter, Finset.mem_insert, exists_eq_or_imp,
            mem_ofPred_eq] at hu ⊢
          rcases hu with ⟨hu, ⟨k, rfl⟩ | h⟩
          · exact absurd ⟨k, hu⟩ hi
          · exact ⟨hu, h⟩
  -- Treat all points occurring in some `c i`.
  obtain ⟨f, hfeq, hfW, hf0, hfind⟩ := key (Finset.univ.biUnion c) (by
    intro u hu
    simp only [Finset.coe_biUnion, Finset.coe_univ, mem_univ, iUnion_true, mem_iUnion] at hu
    obtain ⟨i, hi⟩ := hu
    exact hcU₀ i hi)
  refine ⟨f, hfeq, hfW, hf0, fun i => (hfind i).mono fun u hu => ?_⟩
  rw [Finset.coe_filter]
  exact ⟨hu, u, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hu⟩, 1, one_smul _ _⟩

/-- **Lemma 5.3** (equivariant general position), as in the blueprint: `Γ` acts freely on `U`
and linearly on the finite-dimensional space `V` via `ρ`; each `c i` meets every orbit at most
once and `|c i| + dim L i ≤ dim V`. Then some equivariant `f : U → V` makes every
`(f u)_{u ∈ c i}` linearly independent modulo `L i`. -/
theorem exists_equivariant_linearIndepOn_mkQ (ρ : Representation K Γ V)
    (hfree : ∀ (g : Γ) (u : U), g • u = u → g = 1)
    [Finite ι] (c : ι → Finset U) (L : ι → Submodule K V)
    (horb : ∀ i, ∀ u ∈ c i, ∀ g : Γ, g • u ∈ c i → g • u = u)
    (hdim : ∀ i, (c i).card + finrank K (L i) ≤ finrank K V) :
    ∃ f : U → V, (∀ (g : Γ) u, f (g • u) = ρ g (f u)) ∧
      ∀ i, LinearIndepOn K (fun u => (L i).mkQ (f u)) (c i : Set U) := by
  obtain ⟨f, hfeq, -, -, hf⟩ := exists_equivariant_linearIndepOn_mkQ_in_subspace ρ ⊤
    (fun _ _ _ => Submodule.mem_top) univ (fun _ _ _ => mem_univ _)
    (fun g u _ => hfree g u) c L (fun _ => subset_univ _) horb
    (fun i => by simpa [finrank_top] using hdim i)
  exact ⟨f, hfeq, hf⟩

end Lemma53

/-! ### Specialization to `𝔖_r` permuting coordinates -/

section Perm

variable [Infinite K] {r : ℕ} {α E ι : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- **Lemma 5.3** for `Γ = 𝔖_r` acting on `U = α^r` and on `V = E^r` by
`(π • x) i = x (π⁻¹ i)`, with the action free on an invariant `U₀ ⊆ α^r` and values in an
invariant subspace `W ≤ E^r`. The resulting `f` vanishes off `U₀`. -/
theorem exists_perm_equivariant_linearIndepOn_mkQ (W : Submodule K (Fin r → E))
    (hW : ∀ (π : Equiv.Perm (Fin r)), ∀ y ∈ W, (fun i => y (π.symm i)) ∈ W)
    (U₀ : Set (Fin r → α))
    (hU₀ : ∀ (π : Equiv.Perm (Fin r)), ∀ x ∈ U₀, (fun i => x (π.symm i)) ∈ U₀)
    (hfree : ∀ (π : Equiv.Perm (Fin r)), ∀ x ∈ U₀, (fun i => x (π.symm i)) = x → π = 1)
    [Finite ι] (c : ι → Finset (Fin r → α)) (L : ι → Submodule K (Fin r → E))
    (hcU₀ : ∀ i, (c i : Set (Fin r → α)) ⊆ U₀)
    (horb : ∀ i, ∀ x ∈ c i, ∀ (π : Equiv.Perm (Fin r)),
      (fun j => x (π.symm j)) ∈ c i → (fun j => x (π.symm j)) = x)
    (hdim : ∀ i, (c i).card + finrank K (L i) ≤ finrank K W) :
    ∃ f : (Fin r → α) → Fin r → E,
      (∀ (π : Equiv.Perm (Fin r)) x, f (fun i => x (π.symm i)) = fun i => f x (π.symm i)) ∧
      (∀ x, f x ∈ W) ∧ (∀ x ∉ U₀, f x = 0) ∧
      ∀ i, LinearIndepOn K (fun x => (L i).mkQ (f x)) (c i : Set (Fin r → α)) := by
  let _ : MulAction (Equiv.Perm (Fin r)) (Fin r → α) :=
    { smul := fun π x i => x (π.symm i)
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let ρ : Representation K (Equiv.Perm (Fin r)) (Fin r → E) :=
    { toFun := fun π => LinearMap.funLeft K E π.symm
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact exists_equivariant_linearIndepOn_mkQ_in_subspace ρ W hW U₀ hU₀ hfree c L hcU₀ horb hdim

end Perm

end TopComb

end
