module

public import TopComb.FlagDiameter.Routes
public import TopComb.FacetPaths.NormalComplexes
public import TopComb.FlagPseudomanifolds.Connectivity

/-!
# Diameter bounds for complexes that are close to flag or close to normal

B. Benedetti and G. Menara, arXiv:2611.08071, Main Theorem B. The parameter
`d` is the number of vertices in each facet, so the dimension is `d - 1`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.Pseudomanifold TopComb.BannerComplexes TopComb.FacetPaths

namespace TopComb.FlagDiameter

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {n d : ℕ}

/-- Flag deficiency, with the empty supremum equal to zero. -/
noncomputable def fd (K : PreAbstractSimplicialComplex ι) : ℕ :=
  sSup {a | ∃ σ ∈ augFaces K, ¬ (K.link σ).IsFlag ∧ a = σ.card + 1}

/-- Flag deficiency ignoring links of dimension at most one. -/
noncomputable def fdStar (K : PreAbstractSimplicialComplex ι) (d : ℕ) : ℕ :=
  sSup {a | ∃ σ ∈ augFaces K, σ.card + 3 ≤ d ∧ ¬ (K.link σ).IsFlag ∧ a = σ.card + 1}

theorem fdStar_le (h : K.IsPure n) :
    fdStar K d ≤ min (fd K) (d - 2) := by
  refine csSup_le' ?_
  rintro _ ⟨σ, hσ, hc, hf, rfl⟩
  refine le_min (le_csSup ⟨n + 2, ?_⟩ ⟨σ, hσ, hf, rfl⟩) (by omega)
  rintro _ ⟨τ, hτ, -, rfl⟩
  rcases hτ with rfl | hτ
  · simp
  · exact Nat.succ_le_succ (h.card_le hτ)

theorem flag_of_isFlag (hflag : K.IsFlag) : Flag (augFaces K) := by
  intro W hW
  rcases W.eq_empty_or_nonempty with rfl | hW0
  · exact empty_mem_augFaces
  have hpair : ∀ u ∈ W, ∀ v ∈ W, {u, v} ∈ K := fun u hu v hv =>
    (hW u hu v hv).resolve_left (insert_ne_empty _ _)
  refine .inr (isFlag_iff.mp hflag hW0 fun t ht htW hc => ?_)
  obtain ⟨a, ha⟩ := ht
  rcases (t.erase a).eq_empty_or_nonempty with h0 | ⟨b, hb⟩
  · have h1 : t = {a, a} := by rw [← insert_erase ha, h0]; simp
    exact h1 ▸ hpair a (htW ha) a (htW ha)
  · have h1 : t.erase a = {b} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb)
      (by rw [card_erase_of_mem ha, card_singleton]; omega)).symm
    rw [← insert_erase ha, h1]
    exact hpair a (htW ha) b (htW (mem_of_mem_erase hb))

theorem normal_augFaces (hK : IsNormalComplex K n) (hne : K ≠ ⊥) :
    Normal (augFaces K) (n + 1) where
  down s hs t hts := by
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact empty_mem_augFaces
    · rcases hs with rfl | hs
      · exact absurd (subset_empty.mp hts) ht.ne_empty
      · exact .inr ((K.isRelLowerSet_faces hs).2 hts ht)
  exists_facet s hs := by
    obtain ⟨A, hA⟩ := exists_facet_of_mem_augFaces hK.1 hne hs
    exact ⟨A.1, .inr A.2.1, hA, A.2.2⟩
  connected σ hσ hc x y hx hy hxσ hyσ :=
    Relation.ReflTransGen.mono (fun a b hab => ⟨hab.1, hab.2.1, .inr hab.2.2⟩) _ _
      (hK.reflTransGen hσ (by omega) hx hy (hxσ.resolve_left (insert_ne_empty _ _))
        (hyσ.resolve_left (insert_ne_empty _ _)))

theorem good_fdStar (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    Good (augFaces K) d (fdStar K d) := by
  intro σ hσ h₁ h₂
  rw [← augFaces_link hσ]
  apply flag_of_isFlag
  by_contra hf
  have h : σ.card + 1 ≤ fdStar K d := by
    refine le_csSup ⟨d, ?_⟩ ⟨σ, hσ, h₂, hf, rfl⟩
    rintro _ ⟨τ, -, hc, -, rfl⟩
    omega
  omega

theorem fd_le_one (hl : ∀ v, {v} ∈ K → (K.link {v}).IsFlag) : fd K ≤ 1 := by
  have aux (σ : Finset ι) (hs : σ ∈ K) : (K.link σ).IsFlag := by
    induction σ using Finset.induction_on with
    | empty => exact (K.isRelLowerSet_faces hs).1.elim fun _ h => (notMem_empty _ h).elim
    | insert v σ hv ih =>
      rcases σ.eq_empty_or_nonempty with rfl | hn
      · exact hl _ hs
      have h := ih ((K.isRelLowerSet_faces hs).2 (subset_insert _ _) hn)
      have hv' : {v} ∈ K.link σ :=
        mem_link_nonempty.mpr ⟨singleton_nonempty _, disjoint_singleton_left.mpr hv,
          by rwa [singleton_union]⟩
      have hh := FlagPseudomanifolds.flag_link h hv'
      rwa [link_link (disjoint_singleton_right.mpr hv), union_singleton] at hh
  refine csSup_le' ?_
  rintro _ ⟨σ, hs, hf, rfl⟩
  rcases hs with rfl | hs
  · simp
  · exact (hf (aux σ hs)).elim

/-- Main Theorem B, including the refined exponent. -/
theorem main_theorem_B (hd : 2 ≤ d) (hK : IsNormalComplex K (d - 1)) (hfin : K.faces.Finite) :
    (dualGraph K (d - 1)).ediam ≤
      ((2 ^ fdStar K d * ((Rigidity.vertices K).ncard - d) : ℕ) : ℕ∞) ∧
    2 ^ fdStar K d * ((Rigidity.vertices K).ncard - d) ≤
      2 ^ min (fd K) (d - 2) * ((Rigidity.vertices K).ncard - d) := by
  refine ⟨SimpleGraph.ediam_le_iff.mpr fun X Y => ?_,
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (fdStar_le hK.1))⟩
  have hne : K ≠ ⊥ := by
    rintro rfl
    exact X.2.1
  have hs := normal_augFaces hK hne
  have hg : Good (augFaces K) (d - 1 + 1) (fdStar K d) := by
    rw [Nat.sub_add_cancel (show 1 ≤ d by omega)]
    exact good_fdStar K d
  obtain ⟨p, U, hv, hp⟩ := hs.short_walk (by omega) hg (.inr X.2.1) X.2.2 (.inr Y.2.1) Y.2.2
  obtain ⟨q, hq, -⟩ := exists_dualGraph_walk p X.2 Y.2
  refine (SimpleGraph.edist_le q).trans (Nat.cast_le.mpr ?_)
  rw [hq]
  refine hp.trans (Nat.mul_le_mul_left _ ?_)
  have hV := Rigidity.finite_vertices hfin
  have hU : U ⊆ hV.toFinset := fun u hu => hV.mem_toFinset.mpr
    (Rigidity.mem_vertices.mpr ((hv u hu).resolve_left (singleton_ne_empty _)))
  rw [Set.ncard_eq_toFinset_card _ hV, Nat.sub_add_cancel (show 1 ≤ d by omega)]
  exact Nat.sub_le_sub_right (card_le_card hU) _

/-- The uniform bound for all finite normal pure complexes. -/
theorem universal_bound (hd : 2 ≤ d) (hK : IsNormalComplex K (d - 1)) (hfin : K.faces.Finite) :
    (dualGraph K (d - 1)).ediam ≤ ((2 ^ (d - 2) * ((Rigidity.vertices K).ncard - d) : ℕ) : ℕ∞) := by
  obtain ⟨h₁, h₂⟩ := main_theorem_B hd hK hfin
  exact h₁.trans (Nat.cast_le.mpr (h₂.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (min_le_right _ _)))))

/-- The linear bound with constant two if all vertex links are flag. -/
theorem locally_flag_bound (hd : 2 ≤ d) (hK : IsNormalComplex K (d - 1)) (hfin : K.faces.Finite)
    (hl : ∀ v, {v} ∈ K → (K.link {v}).IsFlag) :
    (dualGraph K (d - 1)).ediam ≤ ((2 * ((Rigidity.vertices K).ncard - d) : ℕ) : ℕ∞) := by
  obtain ⟨h₁, h₂⟩ := main_theorem_B hd hK hfin
  refine h₁.trans (Nat.cast_le.mpr (h₂.trans (Nat.mul_le_mul_right _ ?_)))
  simpa using Nat.pow_le_pow_right (n := 2) (by decide)
    ((min_le_left (fd K) (d - 2)).trans (fd_le_one hl))

end TopComb.FlagDiameter
