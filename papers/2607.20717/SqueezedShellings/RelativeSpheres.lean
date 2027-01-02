module

public import SqueezedShellings.SqueezedSpheres
public import TopComb.Evasive.Decomposable

/-!
# Relative squeezed spheres are shellable

Definition 3.6, Propositions 3.7 and 3.9, Remark 3.8 and Theorem 3.12 of arXiv:2607.20717.

* `SqueezedShellings.orderJ`: the order `<_J`, in which the facets of `B(J)` come first;
  `SqueezedShellings.proposition_3_7`, `SqueezedShellings.remark_3_8`: it is a total order that
  extends `<_p`.
* `SqueezedShellings.proposition_3_9`: in a shelling order of `S(I)`, the sets `U_11(I, J)`,
  `U_12(I, J)` and `U_2(I)` come one after another.
* `SqueezedShellings.theorem_3_12`: **relative squeezed spheres are shellable spheres**;
  `SqueezedShellings.theorem_3_12_order`: the shelling order of the proof.
* `SqueezedShellings.theorem_2_7`: the relative squeezed ball `B(I, J)` is a ball, and it is
  constructible; `SqueezedShellings.isSimplicialBall_ball`: squeezed balls are balls.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb TopComb.Squeezed

namespace SqueezedShellings

variable {t : ℕ} {I J : Finset (Fin t → ℕ)} {a b : Fin t → ℕ}
  {r : (Fin t → ℕ) → (Fin t → ℕ) → Prop}

/-! ### The order of the facets of `B(I)` with the facets of `B(J)` first -/

/-- **Definition 3.6.** For facets `G` and `F` of `B(I)`, `G <_J F` if one of the following holds:
`G ∈ B(J)` and `F ∉ B(J)`; `G` and `F` are both in `B(J)` and `G` comes before `F` in the order `r`;
`G` and `F` are both in `B(I) ∖ B(J)` and `G` comes before `F` in the order `r`. In the definition
of the paper, `r` is the reverse lexicographic order `TopComb.Squeezed.RevLex`. -/
def orderJ (r : (Fin t → ℕ) → (Fin t → ℕ) → Prop) (I J : Finset (Fin t → ℕ)) (b a : Fin t → ℕ) :
    Prop :=
  (b ∈ ideal J ∧ a ∉ ideal J) ∨
  (b ∈ ideal J ∧ a ∈ ideal J ∧ r b a) ∨
  (b ∈ ideal I \ ideal J ∧ a ∈ ideal I \ ideal J ∧ r b a)

theorem orderJ_iff (ha : a ∈ ideal I) (hb : b ∈ ideal I) :
    orderJ r I J b a ↔ blockOrder (ideal J) r b a := by
  simp [orderJ, blockOrder, mem_sdiff, ha, hb]

theorem isLinearExtension_congr {D : Finset (Fin t → ℕ)} {r' : (Fin t → ℕ) → (Fin t → ℕ) → Prop}
    (h : ∀ a ∈ D, ∀ b ∈ D, r' b a ↔ r b a) (hr : IsLinearExtension D r) :
    IsLinearExtension D r' where
  irrefl := fun a ha h' => hr.irrefl a ha ((h a ha a ha).1 h')
  trans := fun a ha b hb c hc h1 h2 => (h c hc a ha).2
    (hr.trans a ha b hb c hc ((h b hb a ha).1 h1) ((h c hc b hb).1 h2))
  total := fun a ha b hb hab =>
    (hr.total a ha b hb hab).imp (h b hb a ha).2 (h a ha b hb).2
  of_lt := fun a ha b hb hab => (h b hb a ha).2 (hr.of_lt a ha b hb hab)

/-- **Remark 3.8.** Proposition 3.7 holds for every total order that extends `<_p` in place of the
reverse lexicographic order. -/
theorem remark_3_8 (hr : IsLinearExtension (ideal I) r) :
    IsLinearExtension (ideal I) (orderJ r I J) :=
  isLinearExtension_congr (fun _ ha _ hb => orderJ_iff ha hb)
    (hr.blockOrder fun b hb a ha hle => (isInitialSet_ideal J).mem_of_le b hb a
      ((isInitialSet_ideal I).isAdmissible a ha) hle)

/-- **Proposition 3.7.** The order `<_J` on the facets of `B(I)` is a total order that extends the
partial order `<_p`. The hypothesis `J ≺_p I` is not needed. -/
theorem proposition_3_7 (I J : Finset (Fin t → ℕ)) :
    IsLinearExtension (ideal I) (orderJ RevLex I J) :=
  remark_3_8 (isLinearExtension_revLex _)

/-- **Proposition 3.9.** There is a shelling order of `S(I)` in which the facets of `U_11(I, J)`
come first, the facets of `U_12(I, J)` come second, and the facets of `U_2(I)` come third. Every
facet belongs to one of the three sets. -/
theorem proposition_3_9 (ht : 1 ≤ t) (I J : Finset (Fin t → ℕ)) :
    ∃ m, ∃ F : Fin m → Finset ℕ, IsShellingOf (sphere I) (2 * t - 2) F ∧
      (∀ j, F j ∈ U₁₁ I J ∨ F j ∈ U₁₂ I J ∨ F j ∈ U₂ I) ∧
      (∀ i j, F i ∈ U₁₁ I J → F j ∈ U₁₂ I J → i < j) ∧
      ∀ i j, F i ∈ U₁₁ I J ∨ F i ∈ U₁₂ I J → F j ∈ U₂ I → i < j := by
  have hJ := proposition_3_7 I J
  obtain ⟨m, e, he⟩ := exists_sphere_list hJ
  have hS : ∀ j, e j ∈ sphereIndex I := fun j => he.1 ▸ Set.mem_range_self j
  have hst := isStrictTotalOrder_sphereLT hJ
  have key : ∀ i j, sphereLT (orderJ RevLex I J) (e i) (e j) → i < j := fun i j h => by
    rcases lt_trichotomy i j with h1 | rfl | h1
    · exact h1
    · exact absurd h (hst.irrefl ⟨e i, hS i⟩)
    · exact absurd (hst.trans ⟨e i, hS i⟩ ⟨e j, hS j⟩ ⟨e i, hS i⟩ h (he.2 j i h1))
        (hst.irrefl ⟨e i, hS i⟩)
  have hsub : ∀ ρ, ρ ∈ U₁₁ I J ∨ ρ ∈ U₁₂ I J → ρ ∈ U₁ I := by
    rintro ρ (⟨a, ha, k, h1, h2, -, h3⟩ | ⟨a, ha, k, h1, h2, -, h3⟩)
    · exact ⟨a, ha, k, h1, h2, h3⟩
    · exact ⟨a, ha, k, h1, h2, h3⟩
  refine ⟨m, fun j => del (e j), theorem_3_5 ht hJ he, fun j => ?_, fun i j hi hj => ?_,
    fun i j hi hj => key i j (remark_3_3 (hS j) (hS i) hj (hsub _ hi))⟩
  · rcases (facetsOf_sphere ht I).subset (hS j).2 with ⟨a, ha, k, h1, h2, h3⟩ | h
    · by_cases h4 : facet a ∈ ball J
      · exact .inl ⟨a, ha, k, h1, h2, h4, h3⟩
      · exact .inr (.inl ⟨a, ha, k, h1, h2, h4, h3⟩)
    · exact .inr (.inr h)
  · obtain ⟨b, hb, l, h1, -, h2, h3⟩ := hi
    obtain ⟨a, ha, k, h4, -, h5, h6⟩ := hj
    have h7 : (b, l) = e i := del_injOn I ⟨hb, h3 ▸ (hS i).2⟩ (hS i) h3
    have h8 : (a, k) = e j := del_injOn I ⟨ha, h6 ▸ (hS j).2⟩ (hS j) h6
    refine key i j ?_
    rw [← h7, ← h8]
    have hs : ∀ c ∈ ideal I, IsSpaced c := fun c hc =>
      ((isInitialSet_ideal I).isAdmissible c hc).isSpaced
    exact .inr (.inl ⟨h4, h1, .inl ⟨(facet_mem_ball_iff ht (hs b hb)).1 h2, fun h =>
      h5 ((facet_mem_ball_iff ht (hs a ha)).2 h)⟩⟩)

/-! ### Relative squeezed balls and spheres are balls and spheres -/

theorem isCombinatorialBall_relBall (ht : 1 ≤ t) (hJI : Prec J I) (hne : (ideal I).Nonempty) :
    (relBall I J).IsCombinatorialBall (2 * t - 1) :=
  isCombinatorialBall_relativeBall (isInitialSet_ideal I) (isInitialSet_ideal J)
    hJI.subset_lowered ht hne

/-- Relative squeezed balls are simplicial balls. -/
theorem isSimplicialBall_relBall (ht : 1 ≤ t) (hJI : Prec J I) (hne : (ideal I).Nonempty) :
    IsSimplicialBall (relBall I J) (2 * t - 1) :=
  ⟨(isShellable_relativeBall (isInitialSet_ideal I) (isInitialSet_ideal J) hJI.subset_lowered
    ht).isPure, LocalHomology.nonempty_homeomorph_closedBall_of_isCombinatorialBall
      (isCombinatorialBall_relBall ht hJI hne)⟩

/-- Relative squeezed spheres are simplicial spheres. -/
theorem isSimplicialSphere_relSphere (ht : 1 ≤ t) (hJI : Prec J I) (hne : (ideal I).Nonempty) :
    IsSimplicialSphere (relSphere I J) (2 * t - 2) :=
  ⟨(isShellable_relativeSphere (isInitialSet_ideal I) (isInitialSet_ideal J) hJI.subset_lowered
    ht).isPure, FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere
      (isCombinatorialSphere_boundary (isInitialSet_ideal I) (isInitialSet_ideal J)
        hJI.subset_lowered ht hne)⟩

/-- **Theorem 2.7** (I. Novik and H. Zheng). The complex `B(I, J)` is a ball of dimension
`2t - 1`, and it is constructible. -/
theorem theorem_2_7 (ht : 1 ≤ t) (hJI : Prec J I) (hne : (ideal I).Nonempty) :
    IsSimplicialBall (relBall I J) (2 * t - 1) ∧ IsConstructible (relBall I J) (2 * t) := by
  have hI := isInitialSet_ideal I
  refine ⟨isSimplicialBall_relBall ht hJI hne, ?_⟩
  obtain ⟨a, ha, haL, -⟩ := hI.exists_forall_pushRight_notMem hne ht
  have h1 : facet a ∈ relBall I J := (facet_mem_relBall_iff ht (hI.isAdmissible a ha).isSpaced).2
    (mem_sdiff.2 ⟨ha, fun h => haL (hJI.subset_lowered h)⟩)
  have h2 := TopComb.IsShellable.isConstructible
    (isShellable_relativeBall hI (isInitialSet_ideal J) hJI.subset_lowered ht) (fun h => by
      have h3 : facet a ∈ (⊥ : PreAbstractSimplicialComplex ℕ) := h ▸ h1
      exact h3)
  rwa [show 2 * t - 1 + 1 = 2 * t by omega] at h2

/-- **Squeezed balls are balls** (G. Kalai), as stated in Section 2.4: for a nonempty initial set
`𝓕(I)`, the complex `B(I)` is a simplicial ball of dimension `2t - 1`. -/
theorem isSimplicialBall_ball (ht : 1 ≤ t) (hne : (ideal I).Nonempty) :
    IsSimplicialBall (ball I) (2 * t - 1) := by
  rw [← relBall_empty]
  exact (theorem_2_7 ht (prec_empty I) hne).1

/-! ### The shelling of the relative squeezed sphere -/

theorem del_mem_U₂_iff {x : (Fin t → ℕ) × Fin (2 * t)} (hx : x ∈ sphereIndex I) :
    del x ∈ U₂ I ↔ Odd ((x.2 : ℕ) + 1) := by
  constructor
  · rintro ⟨a, ha, k, h1, -, h3⟩
    obtain rfl := del_injOn I ⟨ha, h3 ▸ hx.2⟩ hx h3
    exact h1
  · intro h
    rcases (proposition_3_1 hx.1 x.2).1 hx.2 with h' | h'
    · exact absurd h'.1 (Nat.not_even_iff_odd.2 h)
    · exact ⟨x.1, hx.1, x.2, h, h'.2, rfl⟩

theorem del_mem_U₁₁_iff {x : (Fin t → ℕ) × Fin (2 * t)} (hx : x ∈ sphereIndex I) :
    del x ∈ U₁₁ I J ↔ x.1 ∈ ideal J ∧ Even ((x.2 : ℕ) + 1) := by
  have hs := ((isInitialSet_ideal I).isAdmissible _ hx.1).isSpaced
  have ht := one_le_of_fin x.2
  constructor
  · rintro ⟨a, ha, k, h1, -, h2, h3⟩
    obtain rfl := del_injOn I ⟨ha, h3 ▸ hx.2⟩ hx h3
    exact ⟨(facet_mem_ball_iff ht hs).1 h2, h1⟩
  · rintro ⟨h, h'⟩
    rcases (proposition_3_1 hx.1 x.2).1 hx.2 with h1 | h1
    · exact ⟨x.1, hx.1, x.2, h', h1.2, (facet_mem_ball_iff ht hs).2 h, rfl⟩
    · exact absurd h' (Nat.not_even_iff_odd.2 h1.1)

private theorem toRidge_side (x : (Fin t → ℕ) × Fin (2 * t)) :
    ((toRidge x).2.2 = true ↔ Even ((x.2 : ℕ) + 1)) ∧
      ((toRidge x).2.2 = false ↔ Odd ((x.2 : ℕ) + 1)) := by
  rcases Nat.even_or_odd ((x.2 : ℕ) + 1) with h | h
  · rw [toRidge_of_even (a := x.1) h]
    simp [h, Nat.not_odd_iff_even.2 h]
  · rw [toRidge_of_odd (a := x.1) h]
    simp [h, Nat.not_even_iff_odd.2 h]

private theorem range_toRidge {m : ℕ} {e : Fin m → (Fin t → ℕ) × Fin (2 * t)}
    {S : Set ((Fin t → ℕ) × Fin (2 * t))} {T : Set ((Fin t → ℕ) × Fin t × Bool)}
    (he : Set.range e = S) (h : ∀ x, x ∈ S ↔ toRidge x ∈ T) :
    Set.range (fun i => toRidge (e i)) = T := by
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    exact (h _).1 (he ▸ Set.mem_range_self j)
  · intro hz
    obtain ⟨x, rfl⟩ := toRidge_surjective z
    obtain ⟨j, rfl⟩ := he.superset ((h x).2 hz)
    exact ⟨j, rfl⟩

/-- **The shelling order in the proof of Theorem 3.12.** First come the facets of `U_2(J)`, in the
reverse of the order `<_{tot,RL}` of the facets of `S(J)`, and then the facets of `S(I)` that do not
belong to `U_11(I, J)`, in the order `<_{J,RL}`. Here `J` is not empty. -/
theorem theorem_3_12_order (ht : 1 ≤ t) (hJI : Prec J I) (hJ : (ideal J).Nonempty)
    {r r' : (Fin t → ℕ) → (Fin t → ℕ) → Prop} (hr : IsLinearExtension (ideal J) r)
    (hr' : IsLinearExtension (ideal I) r') {k n : ℕ}
    {g : Fin k → (Fin t → ℕ) × Fin (2 * t)} {e : Fin n → (Fin t → ℕ) × Fin (2 * t)}
    (hg : IsIncreasingList {x ∈ sphereIndex J | del x ∈ U₂ J} (sphereLT r) g)
    (he : IsIncreasingList {x ∈ sphereIndex I | del x ∉ U₁₁ I J} (sphereLT (orderJ r' I J)) e) :
    IsShellingOf (relSphere I J) (2 * t - 2)
      (Fin.append (fun i => del (g i.rev)) fun j => del (e j)) := by
  have hg1 : Set.range (fun i => toRidge (g i)) =
      {x | x ∈ boundaryRidges (ideal J) ∧ x.2.2 = false} := by
    refine range_toRidge hg.1 fun x => and_congr_right_iff.2 (fun hx => ?_) |>.trans
      (and_congr_left' mem_sphereIndex)
    exact (del_mem_U₂_iff hx).trans (toRidge_side x).2.symm
  have he1 : Set.range (fun i => toRidge (e i)) =
      {x | x ∈ boundaryRidges (ideal I) ∧ ¬ (x.1 ∈ ideal J ∧ x.2.2 = true)} := by
    refine range_toRidge he.1 fun x => and_congr_right_iff.2 (fun hx => ?_) |>.trans
      (and_congr_left' mem_sphereIndex)
    exact not_congr ((del_mem_U₁₁_iff hx).trans (and_congr_right' (toRidge_side x).1.symm))
  have heI : ∀ i, (e i).1 ∈ ideal I := fun i => (he.1.subset (Set.mem_range_self i)).1.1
  obtain ⟨h1, h2⟩ := isShellingOrder_relativeSphere (isInitialSet_ideal I) (isInitialSet_ideal J)
    hJI.subset_lowered ht hJ hr hr' hg1 (fun i j hij => sphereLT_iff.1 (hg.2 i j hij)) he1
    (fun i j hij => sphereLT_iff.1 (by
      have h := he.2 i j hij
      simp only [sphereLT, orderJ_iff (heI j) (heI i)] at h
      exact h))
  simp only [ridge_toRidge] at h1 h2
  exact ⟨h1, h2.symm⟩

/-- **Theorem 3.12.** Let `J ≺_p I`. The relative squeezed sphere `S(I, J) = ∂B(I, J)` is a
shellable sphere. -/
theorem theorem_3_12 (ht : 1 ≤ t) (hJI : Prec J I) (hne : (ideal I).Nonempty) :
    IsSimplicialSphere (relSphere I J) (2 * t - 2) ∧ (relSphere I J).IsShellable (2 * t - 2) :=
  ⟨isSimplicialSphere_relSphere ht hJI hne, isShellable_relativeSphere (isInitialSet_ideal I)
    (isInitialSet_ideal J) hJI.subset_lowered ht⟩

end SqueezedShellings
