module

public import TopComb.DavisComplex.Contractible
public import TopComb.DavisComplex.Distance
public import TopComb.DavisComplex.FiniteSubgroups
public import TopComb.Nerve.UpperFiber

/-!
# Fixed points of finite subgroups on the Davis complex

Let `cs : CoxeterSystem M W` be a Coxeter system with finitely many simple reflections. The action
of `W` on the Davis complex preserves the types of the cosets, so the set of the fixed points of a
subgroup `G` is the order complex of the poset of the cosets that are fixed by `G`.

* `TopComb.DavisComplex.contractibleSpace_of_projection`: a criterion for the contractibility of
  an order complex.
* `TopComb.DavisComplex.nearest`: the elements of a coset with the smallest distance to `W_S` form a
  coset.
* `TopComb.DavisComplex.contractibleSpace_fixedCosets`: **the set of the fixed points of every
  finite subgroup is contractible.**

By `TopComb.DavisComplex.finite_subgroup_iff` a subgroup with a fixed point is finite. Hence the
Davis complex is a classifying space for proper actions of `W`, with a finite quotient. In the book
of M. W. Davis this is deduced from the nonpositively curved metric of G. Moussong. The proof here
is combinatorial. It builds the poset of fixed cosets in the order of the distance to a fixed coset.

## References

* G. Moussong, *Hyperbolic Coxeter groups*, Ph.D. thesis, The Ohio State University, 1988.
* M. W. Davis, *The geometry and topology of Coxeter groups*, Princeton University Press, 2008.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopComb.Nerve TopComb.Coxeter
open scoped ContinuousMap

namespace TopComb.DavisComplex

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-! ### A criterion for contractibility -/

section Criterion

variable {P : Type*} [PartialOrder P]

/-- The elements above a given element form a contractible poset. -/
theorem contractibleSpace_Ici (E : P) :
    ContractibleSpace (Realization (orderComplex (Set.Ici E))) := by
  classical
  have : ContractibleSpace (Realization (orderComplex (Set.Ici E)ᵒᵈ)) :=
    contractibleSpace_realization_orderComplex_of_forall_le
      (P := (Set.Ici E)ᵒᵈ) (OrderDual.toDual ⟨E, le_rfl⟩) fun C => (OrderDual.ofDual C).2
  exact (orderComplexDualHomeomorph (Set.Ici E)).toHomotopyEquiv.contractibleSpace

/-- **A criterion for contractibility.** Let `p` be an idempotent map of a poset with `p C ≤ C`, and
let `κ` be a function to the natural numbers with `κ (p C) < κ E` for all elements `E = p E` with
`E ≤ C` and `E ≠ p C`. Suppose that the elements `C ≥ E` with `p C ≠ E` form a contractible poset
for every `E = p E` other than a minimum `c` of `κ`, and that only finitely many such `E` have
bounded values `κ E`. Then the poset is contractible. -/
theorem contractibleSpace_of_projection (p : P → P) (κ : P → ℕ) (c : P) (hp : ∀ C, p C ≤ C)
    (hpp : ∀ C, p (p C) = p C) (hc : p c = c)
    (hκ : ∀ E C, E ≤ C → p E = E → E ≠ p C → κ (p C) < κ E)
    (hmin : ∀ E, p E = E → κ c ≤ κ E) (hfin : ∀ n, {E | p E = E ∧ κ E ≤ n}.Finite)
    (hL : ∀ E, p E = E → E ≠ c →
      ContractibleSpace (Realization (orderComplex {C | E ≤ C ∧ p C ≠ E}))) :
    ContractibleSpace (Realization (orderComplex P)) := by
  classical
  let U (F : Finset P) : Set P := {C | ∃ E ∈ F, E ≤ C}
  have hU (F : Finset P) : IsUpperSet (U F) := fun C D h ⟨E, hE, hEC⟩ => ⟨E, hE, hEC.trans h⟩
  have key (F : Finset P) (hF : ∀ E ∈ F, p E = E) (hcF : c ∈ F)
      (hcl : ∀ E ∈ F, ∀ E', p E' = E' → κ E' < κ E → E' ∈ F) :
      ContractibleSpace (Poly Δ[U F]) := by
    induction F using Finset.strongInduction with
    | H F ih =>
      by_cases h₀ : (F.erase c).Nonempty
      · obtain ⟨E, hE, hmax⟩ := (F.erase c).exists_max_image κ h₀
        have hEF := Finset.mem_of_mem_erase hE
        have hEc := Finset.ne_of_mem_erase hE
        have hmax' : ∀ E' ∈ F, κ E' ≤ κ E := fun E' hE' => by
          rcases eq_or_ne E' c with rfl | h
          · exact hmin E (hF E hEF)
          · exact hmax E' (Finset.mem_erase.mpr ⟨h, hE'⟩)
        have h₁ := ih _ (Finset.erase_ssubset hEF) (fun E' h => hF E' (Finset.mem_of_mem_erase h))
          (Finset.mem_erase.mpr ⟨hEc.symm, hcF⟩) fun E' hE' E'' h h' =>
            Finset.mem_erase.mpr ⟨by
              rintro rfl
              exact absurd (hmax' E' (Finset.mem_of_mem_erase hE')) (not_le.mpr h'),
              hcl E' (Finset.mem_of_mem_erase hE') E'' h h'⟩
        have h₂ : U F = U (F.erase E) ∪ Set.Ici E := by
          ext C
          constructor
          · rintro ⟨E', hE', h⟩
            rcases eq_or_ne E' E with rfl | hne
            · exact .inr h
            · exact .inl ⟨E', Finset.mem_erase.mpr ⟨hne, hE'⟩, h⟩
          · rintro (⟨E', hE', h⟩ | h)
            · exact ⟨E', Finset.mem_of_mem_erase hE', h⟩
            · exact ⟨E, hEF, h⟩
        have h₃ : U (F.erase E) ∩ Set.Ici E = {C | E ≤ C ∧ p C ≠ E} := by
          ext C
          constructor
          · rintro ⟨⟨E', hE', h⟩, hEC⟩
            refine ⟨hEC, fun hpC => ?_⟩
            have hE'F := Finset.mem_of_mem_erase hE'
            have h₄ := hκ E' C h (hF E' hE'F) (by
              rw [hpC]
              exact Finset.ne_of_mem_erase hE')
            rw [hpC] at h₄
            exact absurd (hmax' E' hE'F) (not_le.mpr h₄)
          · rintro ⟨hEC, hpC⟩
            exact ⟨⟨p C, Finset.mem_erase.mpr ⟨hpC, hcl E hEF _ (hpp C)
              (hκ E C hEC (hF E hEF) hpC.symm)⟩, hp C⟩, hEC⟩
        have h₄ := contractibleSpace_poly_fullSub (contractibleSpace_Ici E)
        have h₅ := contractibleSpace_poly_fullSub (hL E (hF E hEF) hEc)
        rw [← h₃, ← fullSub_inf_fullSub] at h₅
        rw [h₂, ← fullSub_union_of_isUpperSet (hU _) (IsUpperSet.Ici E)]
        obtain ⟨e, -⟩ := exists_homotopyEquiv_inclusion_sup Δ[U (F.erase E)] Δ[Set.Ici E]
        exact e.symm.contractibleSpace
      · have h₁ : U F = Set.Ici c := by
          ext C
          refine ⟨fun ⟨E, hE, h⟩ => ?_, fun h => ⟨c, hcF, h⟩⟩
          rcases eq_or_ne E c with rfl | hne
          · exact h
          · exact absurd ⟨E, Finset.mem_erase.mpr ⟨hne, hE⟩⟩ h₀
        rw [h₁]
        exact contractibleSpace_poly_fullSub (contractibleSpace_Ici c)
  let X := orderComplex P
  suffices ContractibleSpace (Poly X.toPreAbstractSimplicialComplex) from
    (Nerve.realizationHomeomorph X).toHomotopyEquiv.contractibleSpace
  refine contractibleSpace_poly_of_finite_faces ⟨{c}, X.singleton_mem _⟩ fun V hV hVX => ?_
  have hV' : (⋃ σ ∈ V, (σ : Set P)).Finite := hV.biUnion fun σ _ => σ.finite_toSet
  obtain ⟨n, hn⟩ := (hV'.image fun C => κ (p C)).bddAbove
  let F := (hfin (max n (κ c))).toFinset
  have hF {E} : E ∈ F ↔ p E = E ∧ κ E ≤ max n (κ c) := Set.Finite.mem_toFinset _
  refine ⟨Δ[U F], fullSub_le _ _, fun σ hσ => ⟨hVX σ hσ, fun C hC => ⟨p C, hF.mpr ⟨hpp C, ?_⟩,
    hp C⟩⟩, key F (fun E hE => (hF.mp hE).1) (hF.mpr ⟨hc, le_max_right _ _⟩)
    fun E hE E' h h' => hF.mpr ⟨h, h'.le.trans (hF.mp hE).2⟩⟩
  exact (hn ⟨C, Set.mem_biUnion hσ hC, rfl⟩).trans (le_max_left _ _)

end Criterion

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open SphericalCoset

/-! ### The nearest elements of a coset -/

variable (S : Set B)

theorem exists_nearestPoint (C : SphericalCoset cs) :
    ∃ x ∈ C, ∀ y ∈ C, parabolicDistance cs S x ≤ parabolicDistance cs S y :=
  C.finite_coe.exists_minimalFor (parabolicDistance cs S) _ C.nonempty |>.imp fun _ h =>
    ⟨h.1, fun _ hy => (le_total _ _).elim id fun h' => h.2 hy h'⟩

/-- An element of a coset with the smallest distance to `W_S`. -/
noncomputable def nearestPoint (C : SphericalCoset cs) : W := (exists_nearestPoint S C).choose

theorem nearestPoint_mem (C : SphericalCoset cs) : nearestPoint S C ∈ C :=
  (exists_nearestPoint S C).choose_spec.1

theorem parabolicDistance_nearestPoint_le {C : SphericalCoset cs} {y : W} (hy : y ∈ C) :
    parabolicDistance cs S (nearestPoint S C) ≤ parabolicDistance cs S y :=
  (exists_nearestPoint S C).choose_spec.2 y hy

/-- The coset of the elements of a spherical coset with the smallest distance to `W_S`. -/
noncomputable def nearest (C : SphericalCoset cs) : SphericalCoset cs :=
  mk (nearestPoint S C) (C.type ∩ nearDirections cs S (nearestPoint S C))
    (C.isSpherical_type.mono Set.inter_subset_left)

variable {S}

/-- **The nearest elements of a coset form a coset.** -/
theorem mem_nearest_iff {C : SphericalCoset cs} {y : W} : y ∈ nearest S C ↔
    y ∈ C ∧ parabolicDistance cs S y = parabolicDistance cs S (nearestPoint S C) := by
  have hx := nearestPoint_mem S C
  set x := nearestPoint S C with hxdef
  have hsph := C.isSpherical_type.mono (Set.inter_subset_left (t := nearDirections cs S x))
  have h₁ : y ∈ nearest S C ↔ x⁻¹ * y ∈ cs.parabolic (C.type ∩ nearDirections cs S x) :=
    mem_mk (hT := hsph)
  have hloc : ∀ i ∈ C.type, parabolicDistance cs S x ≤ parabolicDistance cs S (x * cs.simple i) :=
    fun i hi => parabolicDistance_nearestPoint_le S ((mem_iff_of_mem hx).mpr
      (by simpa using cs.simple_mem_parabolic hi))
  rw [h₁]
  constructor
  · intro h
    have h₂ := cs.parabolic_mono Set.inter_subset_left h
    refine ⟨(mem_iff_of_mem hx).mpr h₂, ?_⟩
    simpa using (parabolicDistance_mul hloc h₂).2.mpr h
  · rintro ⟨hy, h⟩
    exact (parabolicDistance_mul hloc ((mem_iff_of_mem hx).mp hy)).2.mp (by simpa using h)

theorem nearest_le (C : SphericalCoset cs) : nearest S C ≤ C := fun _ h => (mem_nearest_iff.mp h).1

theorem mem_nearest_iff_forall {C : SphericalCoset cs} {y : W} : y ∈ nearest S C ↔
    y ∈ C ∧ ∀ z ∈ C, parabolicDistance cs S y ≤ parabolicDistance cs S z := by
  rw [mem_nearest_iff]
  refine and_congr_right fun hy => ⟨fun h z hz => h ▸ parabolicDistance_nearestPoint_le S hz,
    fun h => le_antisymm (h _ (nearestPoint_mem S C)) (parabolicDistance_nearestPoint_le S hy)⟩

theorem nearest_nearest (C : SphericalCoset cs) : nearest S (nearest S C) = nearest S C := by
  refine le_antisymm (nearest_le _) fun y hy => mem_nearest_iff_forall.mpr ⟨hy, fun z hz => ?_⟩
  exact (mem_nearest_iff_forall.mp hy).2 z (nearest_le C hz)

theorem smul_nearest {g : W} (hg : g ∈ cs.parabolic S) (C : SphericalCoset cs) :
    g • nearest S C = nearest S (g • C) := by
  ext y
  have h (z : W) : parabolicDistance cs S (g⁻¹ * z) = parabolicDistance cs S z :=
    parabolicDistance_mul_left (inv_mem hg) z
  rw [mem_smul_iff, mem_nearest_iff_forall, mem_nearest_iff_forall, mem_smul_iff, h]
  refine and_congr_right fun _ => ⟨fun h₁ z hz => ?_, fun h₁ z hz => ?_⟩
  · rw [← h z]
    exact h₁ _ (mem_smul_iff.mp hz)
  · have h₂ := h₁ (g * z) (mem_smul_iff.mpr (by simpa using hz))
    rwa [parabolicDistance_mul_left hg] at h₂

/-- All elements of a coset `E` with `nearest S E = E` have the same distance to `W_S`. -/
theorem parabolicDistance_eq_of_mem {E : SphericalCoset cs} (hE : nearest S E = E) {x y : W}
    (hx : x ∈ E) (hy : y ∈ E) : parabolicDistance cs S x = parabolicDistance cs S y := by
  rw [← hE] at hx hy
  exact (mem_nearest_iff.mp hx).2.trans (mem_nearest_iff.mp hy).2.symm

variable (S) in
/-- The order in which the cosets are added: by the distance to `W_S`, and by the rank for cosets of
the same distance, larger cosets first. -/
noncomputable def nearestKey (C : SphericalCoset cs) : ℕ :=
  parabolicDistance cs S (nearestPoint S C) * (Nat.card B + 1) + (Nat.card B - C.type.ncard)

theorem nearestKey_lt [Finite B] {E C : SphericalCoset cs} (hEC : E ≤ C) (hE : nearest S E = E)
    (hne : E ≠ nearest S C) : nearestKey S (nearest S C) < nearestKey S E := by
  have h₁ : parabolicDistance cs S (nearestPoint S (nearest S C)) =
      parabolicDistance cs S (nearestPoint S C) :=
    (mem_nearest_iff.mp (nearestPoint_mem S (nearest S C))).2
  have h₂ := parabolicDistance_nearestPoint_le S (hEC (nearestPoint_mem S E))
  rw [nearestKey, nearestKey, h₁]
  rcases h₂.lt_or_eq with h₃ | h₃
  · have h₄ := Nat.mul_le_mul_right (Nat.card B + 1) h₃
    rw [Nat.succ_mul] at h₄
    omega
  · have h₄ : E < nearest S C := lt_of_le_of_ne (fun y hy => mem_nearest_iff.mpr ⟨hEC hy,
      (parabolicDistance_eq_of_mem hE hy (nearestPoint_mem S E)).trans h₃.symm⟩) hne
    have h₅ := Set.ncard_lt_ncard (type_ssubset h₄) (Set.toFinite _)
    have h₆ := Set.ncard_le_card (nearest S C).type
    rw [h₃]
    omega

/-- For a coset `E = nearest S E` and a coset `C ≥ E`, the nearest elements of `C` are the elements
of `E` if and only if all near directions in the type of `C` belong to the type of `E`. -/
theorem nearest_eq_iff {E C : SphericalCoset cs} (hE : nearest S E = E) (hEC : E ≤ C) {e : W}
    (he : e ∈ E) : nearest S C = E ↔ C.type ∩ nearDirections cs S e ⊆ E.type := by
  have hmem {C : SphericalCoset cs} (h : e ∈ C) (i : B) : e * cs.simple i ∈ C ↔ i ∈ C.type := by
    rw [mem_iff_of_mem h, inv_mul_cancel_left, cs.simple_mem_parabolic_iff]
  constructor
  · rintro h i ⟨hi, hi'⟩
    rw [← hmem he, ← h, mem_nearest_iff_forall]
    refine ⟨(hmem (hEC he) i).mpr hi, fun z hz => le_trans hi' ?_⟩
    exact (mem_nearest_iff_forall.mp (h.symm ▸ he)).2 z hz
  · intro h
    have hloc : ∀ i ∈ C.type, parabolicDistance cs S e ≤ parabolicDistance cs S (e * cs.simple i) :=
      fun i hi => by
        by_contra h₁
        have h₂ : i ∈ E.type := h ⟨hi, (not_le.mp h₁).le⟩
        exact h₁ (parabolicDistance_eq_of_mem hE he ((hmem he i).mpr h₂)).le
    ext y
    rw [mem_nearest_iff_forall]
    constructor
    · rintro ⟨hy, hy'⟩
      have h₁ := (mem_iff_of_mem (hEC he)).mp hy
      have h₂ := (parabolicDistance_mul hloc h₁).2.mp (by
        rw [mul_inv_cancel_left]
        refine le_antisymm (hy' e (hEC he)) ?_
        simpa using (parabolicDistance_mul hloc h₁).1)
      exact (mem_iff_of_mem he).mpr (cs.parabolic_mono h h₂)
    · intro hy
      refine ⟨hEC hy, fun z hz => ?_⟩
      rw [parabolicDistance_eq_of_mem hE hy he]
      simpa using (parabolicDistance_mul hloc ((mem_iff_of_mem (hEC he)).mp hz)).1

/-- If all near directions at an element of a coset `E = nearest S E` belong to the type of `E`,
then `E` is the coset `W_S`. -/
theorem eq_mk_one_of_nearDirections_subset (hS : IsSpherical cs S) {E : SphericalCoset cs}
    (hE : nearest S E = E) {e : W} (he : e ∈ E) (h : nearDirections cs S e ⊆ E.type) :
    E = mk 1 S hS := by
  have hmem (i : B) : e * cs.simple i ∈ E ↔ i ∈ E.type := by
    rw [mem_iff_of_mem he, inv_mul_cancel_left, cs.simple_mem_parabolic_iff]
  have hloc : ∀ i ∈ (Set.univ : Set B),
      parabolicDistance cs S e ≤ parabolicDistance cs S (e * cs.simple i) := fun i _ => by
    by_contra h₁
    have h₂ : i ∈ E.type := h (not_le.mp h₁).le
    exact h₁ (parabolicDistance_eq_of_mem hE he ((hmem i).mpr h₂)).le
  have huniv (t : W) : t ∈ cs.parabolic Set.univ := by
    rw [cs.parabolic_univ]
    trivial
  have h₀ : parabolicDistance cs S e = 0 := by
    have h₁ := (parabolicDistance_mul hloc (huniv e⁻¹)).1
    rwa [mul_inv_cancel, parabolicDistance_eq_zero_iff.mpr (one_mem _), Nat.le_zero] at h₁
  have hD : E.type = nearDirections cs S e := (subset_antisymm h fun i hi =>
    (parabolicDistance_eq_of_mem hE ((hmem i).mpr hi) he).le).symm
  ext y
  have h₁ := (parabolicDistance_mul hloc (huniv (e⁻¹ * y))).2
  rw [mul_inv_cancel_left, h₀, parabolicDistance_eq_zero_iff, Set.univ_inter, ← hD] at h₁
  rw [mem_iff_of_mem he, ← h₁, mem_mk (hT := hS), inv_one, one_mul]

/-! ### Fixed cosets -/

variable (cs) in
/-- The poset of the spherical cosets that are fixed by a subgroup. -/
def fixedCosets (G : Subgroup W) : Set (SphericalCoset cs) := {C | ∀ g ∈ G, g • C = C}

theorem mk_mem_fixedCosets {G : Subgroup W} {E : SphericalCoset cs} (hE : E ∈ fixedCosets cs G)
    {e : W} (he : e ∈ E) {T : Set B} (hT : IsSpherical cs T) (h : E.type ⊆ T) :
    mk e T hT ∈ fixedCosets cs G := fun g hg => by
  refine MulAction.mem_stabilizer_iff.mp (mem_stabilizer_mk_iff.mpr (cs.parabolic_mono h ?_))
  rw [mul_assoc]
  refine (mem_iff_of_mem he).mp ?_
  rw [← hE g hg, mem_smul_iff]
  simpa using he

/-- The poset of the fixed cosets of a subgroup of a finite standard parabolic subgroup is
contractible. -/
theorem contractibleSpace_fixedCosets_of_le [Finite B] (hS : IsSpherical cs S) {G : Subgroup W}
    (hG : G ≤ cs.parabolic S) :
    ContractibleSpace (Realization (orderComplex (fixedCosets cs G))) := by
  classical
  have hc : mk 1 S hS ∈ fixedCosets cs G := fun g hg =>
    MulAction.mem_stabilizer_iff.mp (mem_stabilizer_mk_iff.mpr (by simpa using hG hg))
  have hdist {y : W} : y ∈ mk 1 S hS ↔ parabolicDistance cs S y = 0 := by
    rw [mem_mk (hT := hS), parabolicDistance_eq_zero_iff, inv_one, one_mul]
  have hc' : nearest S (mk 1 S hS) = mk 1 S hS :=
    le_antisymm (nearest_le _) fun y hy => mem_nearest_iff_forall.mpr ⟨hy, fun z _ => by
      rw [hdist.mp hy]
      exact Nat.zero_le _⟩
  let p (C : fixedCosets cs G) : fixedCosets cs G :=
    ⟨nearest S C.1, fun g hg => by rw [smul_nearest (hG hg), C.2 g hg]⟩
  have hp {E : fixedCosets cs G} (h : p E = E) : nearest S E.1 = E.1 := congrArg Subtype.val h
  refine contractibleSpace_of_projection p (fun C => nearestKey S C.1) ⟨_, hc⟩
    (fun C => nearest_le C.1) (fun C => Subtype.ext (nearest_nearest C.1)) (Subtype.ext hc')
    (fun E C hEC hE hne => nearestKey_lt hEC (hp hE) fun h => hne (Subtype.ext h))
    (fun E hE => ?_) (fun n => ?_) fun E hE hne => ?_
  · have h₁ := hdist.mp (nearestPoint_mem S (mk 1 S hS))
    change nearestKey S (mk 1 S hS) ≤ nearestKey S E.1
    rw [nearestKey, nearestKey, h₁]
    rcases Nat.eq_zero_or_pos (parabolicDistance cs S (nearestPoint S E.1)) with h₂ | h₂
    · have h₃ : E.1 ≤ mk 1 S hS := fun y hy => hdist.mpr
        ((parabolicDistance_eq_of_mem (hp hE) hy (nearestPoint_mem S E.1)).trans h₂)
      have h₄ := Set.ncard_le_ncard (type_mono h₃) (Set.toFinite _)
      omega
    · have h₃ := Nat.mul_le_mul_right (Nat.card B + 1) h₂
      omega
  · have hfin := (finite_parabolicDistance_le hS n).prod (Set.finite_univ (α := Set B))
    refine Set.Finite.of_finite_image (f := fun E => (nearestPoint S E.1, E.1.type))
      (hfin.subset ?_) fun E _ E' _ h => ?_
    · rintro _ ⟨E, ⟨-, hE⟩, rfl⟩
      refine ⟨le_trans ?_ hE, Set.mem_univ _⟩
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
      refine Subtype.ext ((eq_mk_of_mem (nearestPoint_mem S E.1)).trans
        ((mk_eq_mk_iff.mpr ⟨h₂, ?_⟩).trans (eq_mk_of_mem (nearestPoint_mem S E'.1)).symm))
      have h₁ : nearestPoint S E.1 = nearestPoint S E'.1 := h₁
      simp [h₁]
  · have hE' := hp hE
    set e := nearestPoint S E.1 with hedef
    have he : e ∈ E.1 := nearestPoint_mem S E.1
    set D := nearDirections cs S e with hDdef
    have hD : IsSpherical cs D := isSpherical_nearDirections hS e
    have hUD : E.1.type ⊆ D := fun i hi => (parabolicDistance_eq_of_mem hE' ((mem_iff_of_mem he).mpr
      (by simpa using cs.simple_mem_parabolic hi)) he).le
    have hDU : ¬ D ⊆ E.1.type := fun h =>
      hne (Subtype.ext (eq_mk_one_of_nearDirections_subset hS hE' he h))
    let P := {C : fixedCosets cs G | E ≤ C ∧ p C ≠ E}
    have hP {C : fixedCosets cs G} (hC : E ≤ C) : C ∈ P ↔ ¬ C.1.type ∩ D ⊆ E.1.type := by
      rw [← nearest_eq_iff hE' hC he]
      exact and_iff_right hC |>.trans (not_congr Subtype.ext_iff)
    have hI (T : Set B) : IsSpherical cs (T ∩ D) := hD.mono Set.inter_subset_right
    have hEle {T : Set B} (hT : IsSpherical cs T) (h : E.1.type ⊆ T) : E.1 ≤ mk e T hT :=
      (le_iff_type_subset he (self_mem_mk e T hT)).mpr (by rwa [type_mk])
    have hsub (C : P) : E.1.type ⊆ C.1.1.type ∩ D := Set.subset_inter (type_mono C.2.1) hUD
    let f : Pᵒᵈ →o Pᵒᵈ :=
      { toFun C := OrderDual.toDual ⟨⟨mk e ((OrderDual.ofDual C).1.1.type ∩ D) (hI _),
          mk_mem_fixedCosets E.2 he (hI _) (hsub _)⟩, (hP (hEle (hI _) (hsub _))).mpr (by
            rw [type_mk, Set.inter_assoc, Set.inter_self]
            exact (hP (OrderDual.ofDual C).2.1).mp (OrderDual.ofDual C).2)⟩
        monotone' C C' h := (mk_le_mk_iff (hT := hI _) (hS := hI _)).mpr
          ⟨Set.inter_subset_inter_left _ (type_mono h), by simp⟩ }
    let c : Pᵒᵈ := OrderDual.toDual ⟨⟨mk e D hD, mk_mem_fixedCosets E.2 he hD hUD⟩,
      (hP (hEle hD hUD)).mpr (by rwa [type_mk, Set.inter_self])⟩
    have : ContractibleSpace (Realization (orderComplex Pᵒᵈ)) :=
      contractibleSpace_realization_orderComplex_of_zigzag' f (OrderHom.const _ c) c
        (fun C => (type_mk_mono (hT := hI _) ((OrderDual.ofDual C).2.1 he)).mpr
          Set.inter_subset_left)
        (fun C => (mk_le_mk_iff (hT := hI _) (hS := hD)).mpr ⟨Set.inter_subset_right, by simp⟩)
        le_rfl
    exact (orderComplexDualHomeomorph P).toHomotopyEquiv.contractibleSpace

/-- **The fixed point sets of the finite subgroups of a Coxeter group on the Davis complex are
contractible.** So the Davis complex is a classifying space for proper actions. -/
theorem contractibleSpace_fixedCosets [Finite B] (G : Subgroup W) [Finite G] :
    ContractibleSpace (Realization (orderComplex (fixedCosets cs G))) := by
  classical
  obtain ⟨w, S, hS, h⟩ := exists_conj_mem_parabolic cs G
  let G' : Subgroup W := G.comap (MulAut.conj w).toMonoidHom
  have hG' : G' ≤ cs.parabolic S := fun g hg => by
    have h₁ := h _ (show w * g * w⁻¹ ∈ G from hg)
    simpa [mul_assoc] using h₁
  have hc := contractibleSpace_fixedCosets_of_le hS hG'
  have hmem {C : SphericalCoset cs} : C ∈ fixedCosets cs G' ↔ w • C ∈ fixedCosets cs G := by
    constructor
    · intro hC g hg
      have h₁ := hC (w⁻¹ * g * w) (show w * (w⁻¹ * g * w) * w⁻¹ ∈ G by simp [mul_assoc, hg])
      rw [mul_smul, mul_smul, inv_smul_eq_iff] at h₁
      exact h₁
    · intro hC g hg
      have h₁ := hC _ (show w * g * w⁻¹ ∈ G from hg)
      rw [mul_smul, mul_smul, inv_smul_smul] at h₁
      exact smul_left_cancel w h₁
  let e : fixedCosets cs G' ≃o fixedCosets cs G :=
    { toFun C := ⟨w • C.1, hmem.mp C.2⟩
      invFun C := ⟨w⁻¹ • C.1, hmem.mpr (by simp)⟩
      left_inv C := Subtype.ext (inv_smul_smul w C.1)
      right_inv C := Subtype.ext (smul_inv_smul w C.1)
      map_rel_iff' := smul_le_smul_iff }
  exact (orderComplexHomeomorphOfOrderIso e).symm.contractibleSpace

end TopComb.DavisComplex
