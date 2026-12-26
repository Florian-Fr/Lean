module

public import TopComb.SimpleHomotopyTypes.CellSequences
public import TopComb.Simplicial.SimpleHomotopy

/-!
# Homotopy equivalences of simply connected complexes are simple

* `TopComb.SimpleHomotopy.Built.trade`: a first cell of dimension `k ≤ 1` can be replaced by a last
  cell of dimension `k + 2`;
* `TopComb.SimpleHomotopy.Built.cancel`: if the first cell has the smallest dimension of all cells
  and the inclusion is injective and surjective in the appropriate dimensions, then this cell and
  one of the next dimension can be removed;
* `TopComb.SimpleHomotopy.Built.isSimple`: the conclusion for sequences of cells.

## References

* J. H. C. Whitehead, *Simplicial spaces, nuclei and m-groups*, 1939.
* M. M. Cohen, *A Course in Simple-Homotopy Theory*, 1973.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike

namespace TopComb.SimpleHomotopy

variable {α γ : Type} {Z : PreAbstractSimplicialComplex γ} {K : PreAbstractSimplicialComplex α}
  {q : Cls (Poly K) (Poly Z)} {l : List ℕ}

theorem exists_vertex (K : PreAbstractSimplicialComplex α) [Nonempty (Poly K)] :
    ∃ y, ({y} : Finset α) ∈ K := by
  obtain ⟨x⟩ := ‹Nonempty (Poly K)›
  obtain ⟨y, hy⟩ := nonempty_of_mem ((mem_poly ..).1 x.2)
  exact ⟨y, mem_of_subset ((mem_poly ..).1 x.2) (Finset.singleton_subset_iff.2 hy)
    (Finset.singleton_nonempty y)⟩

theorem simplyConnectedSpace_of_isSimple {K' : PreAbstractSimplicialComplex γ}
    {κ : Cls (Poly K) (Poly K')} (hκ : IsSimple K K' κ) [SimplyConnectedSpace (Poly K)] :
    SimplyConnectedSpace (Poly K') := by
  obtain ⟨e, -⟩ := hκ.isEquiv.nonempty
  exact e.symm.simplyConnectedSpace

/-- Maps of a sphere of dimension at most `1` to a simply connected space are null. -/
theorem isNull_sph_of_le_two {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] {k : ℕ}
    (hk : k ≤ 2) (θ : Cls (SphPoly k) X) : IsNull θ := by
  rcases hk.lt_or_eq with hk | rfl
  · exact isNull_of_card_le_one (fun s hs =>
      (card_le_of_mem_sph hs).trans (Nat.lt_succ_iff.1 hk)) θ
  · exact isNull_circle θ

/-- **Trading cells.** A first cell of dimension `k ≤ 1` can be replaced by a last cell of dimension
`k + 2`. -/
theorem Built.trade [SimplyConnectedSpace (Poly K)] [SimplyConnectedSpace (Poly Z)] {k : ℕ}
    (hk : k ≤ 1) (h : Built Z K q (k :: l)) : Built Z K q (l ++ [k + 2]) := by
  classical
  cases h with
  | @cons _ _ _ L _ _ ψ j q₁ _ a b h =>
  subst h
  obtain ⟨y, hy⟩ := exists_vertex K
  obtain ⟨z, hz⟩ := exists_vertex Z
  have hK := a.finite
  -- the first cell is a wedge summand
  obtain ⟨θ, hθ, hθ'⟩ := a.exists_wedge (isNull_sph_of_le_two (by omega) ψ) hy
  have b₁ := b.comp_right hθ
  obtain ⟨c, c', hc, hc', hcA⟩ := exists_sph_susp (n := k)
  obtain ⟨_, W', i, hi⟩ := exists_att (T := susp (Sph k)) (finite_wedge (P := Sph k) (y := y) hK)
    (wedgeInl (Sph k) K y)
  have hs := isSimple_wedge_cone hK hy hi
  rw [hcA (finite_wedge hK)] at hi
  -- the same cell for `Z`
  have hZ := b.finite_right
  let χ := (q₁ ⊚ θ) ⊚ wedgeInl (Sph k) K y ⊚ c
  obtain ⟨_, Z₁, i₁, h₁⟩ := exists_att (T := Sph (k + 1)) hZ χ
  obtain ⟨q₂, h₂, h₃⟩ := b₁.slide hi h₁
  obtain ⟨η, hη, hη'⟩ := h₁.exists_wedge (isNull_sph_of_le_two (by omega) χ) hz
  obtain ⟨d, d', hd, hd', hdA⟩ := exists_sph_susp (n := k + 1)
  obtain ⟨_, Z₂, i₂, h₄⟩ := exists_att (T := susp (Sph (k + 1)))
    (finite_wedge (P := Sph (k + 1)) (y := z) hZ) (wedgeInl (Sph (k + 1)) Z z)
  have hs₂ := isSimple_wedge_cone hZ hz h₄
  rw [hdA (finite_wedge hZ)] at h₄
  obtain ⟨η', hη₁, hη₂, hη₃⟩ := hη.exists_inv
  have h₅ := h₄.left (ψ := η ⊚ wedgeInl (Sph (k + 1)) Z z ⊚ d) hη₁
    (by rw [comp_comp_eq hη₂, one_comp])
  obtain ⟨s, hs₃, hs₄, -⟩ := hs₂.exists_inv
  have h₆ := ((h₂.append h₅).comp_right hs).comp_left hs₃
  have key : s ⊚ ((i₂ ⊚ η') ⊚ q₂) ⊚ i ⊚ wedgeInr (Sph k) K y = q₁ ⊚ j := by
    rw [comp_assoc _ q₂, comp_comp_eq h₃, comp_assoc i₁, comp_assoc q₁, hθ', comp_assoc, ← hη',
      comp_assoc η, comp_comp_eq hη₂, one_comp, ← comp_assoc i₂, ← comp_assoc s, hs₄, one_comp]
  rw [← key]
  exact h₆

attribute [local instance] sphGroup

/-- Classes of maps of complexes with faces of at most `m` vertices to `|K|` are null if they are so
in `|Z|`. -/
def ReflectsNull (q : Cls (Poly K) (Poly Z)) (m : ℕ) : Prop :=
  ∀ {τ : Type} [Finite τ] (T : AbstractSimplicialComplex τ), (∀ s ∈ T, s.card ≤ m) →
    ∀ θ : Cls (Poly T.toPreAbstractSimplicialComplex) (Poly K), IsNull (q ⊚ θ) → IsNull θ

/-- Classes of maps of complexes with faces of at most `m` vertices to `|Z|` come from `|K|`. -/
def Lifts (q : Cls (Poly K) (Poly Z)) (m : ℕ) : Prop :=
  ∀ {τ : Type} [Finite τ] (T : AbstractSimplicialComplex τ), (∀ s ∈ T, s.card ≤ m) →
    ∀ θ : Cls (Poly T.toPreAbstractSimplicialComplex) (Poly Z), ∃ θ', q ⊚ θ' = θ

/-- The case of `Built.cancel` in which the first cell is the only cell of its dimension. -/
theorem Built.cancel_aux [SimplyConnectedSpace (Poly K)] [SimplyConnectedSpace (Poly Z)] {n : ℕ}
    (h : Built Z K q ((n + 2) :: l)) (hl : ∀ m ∈ l, n + 3 ≤ m) (hq : ReflectsNull q (n + 2))
    (hq' : Lifts q (n + 3)) :
    ∃ l', Built Z K q l' ∧ l'.length + 1 = l.length ∧ ∀ m ∈ l', n + 3 ≤ m := by
  classical
  cases h with
  | @cons _ _ _ L _ _ ψ j q₁ _ a b h =>
  subst h
  have hK := a.finite
  obtain ⟨y, hy⟩ := exists_vertex K
  have hψ : IsNull ψ := hq (Sph (n + 2)) (fun _ hs => card_le_of_mem_sph hs) ψ (by
    rw [comp_assoc]
    exact a.isNull_comp.comp_left q₁)
  obtain ⟨θ, hθ, hθ'⟩ := a.exists_wedge hψ hy
  have : SimplyConnectedSpace (Poly L) := a.simplyConnectedSpace (by omega)
  obtain ⟨θ', hθ₁, hθ₂, -⟩ := hθ.exists_inv
  have : SimplyConnectedSpace (Poly (wedge (Sph (n + 2)) K y)) :=
    simplyConnectedSpace_of_isSimple hθ₁
  let F := q₁ ⊚ θ
  have hF : F ⊚ wedgeInr (Sph (n + 2)) K y = q₁ ⊚ j := by rw [comp_assoc, hθ']
  -- the twist
  obtain ⟨u, hu⟩ := hq' (susp (Sph (n + 2))) (fun s hs => card_le_of_mem_susp
    (fun _ hs => card_le_of_mem_sph hs) hs) (F ⊚ wedgeInl (Sph (n + 2)) K y)
  obtain ⟨α', hα, hα₁, hα₂⟩ := exists_twist hK hy u
  have hnull := hα₂ F (by rw [← comp_assoc F, hF, hu])
  obtain ⟨c, c', hc, hc', hcA⟩ := exists_sph_susp (n := n + 2)
  let x : Cls (SphPoly (n + 3)) _ := α' ⊚ wedgeInl (Sph (n + 2)) K y ⊚ c
  have hx : IsNull (F ⊚ x) := by
    have := hnull.comp_right c
    rwa [comp_assoc F, comp_assoc α'] at this
  -- a left inverse of the class `x`
  obtain ⟨ρ, hρ⟩ := exists_wedge_retraction (P := Sph (n + 2)) (K := K) (y := y)
  obtain ⟨α'', -, hα₃, -⟩ := hα.exists_inv
  let r := c' ⊚ ρ ⊚ α''
  have hr : r ⊚ x = one _ := by
    rw [comp_assoc, comp_assoc, comp_comp_eq hα₃, one_comp, comp_comp_eq hρ, one_comp, hc]
  have hone : ∀ e : ℤ, e • one (SphPoly (n + 3)) = one _ → e = 1 := fun e he =>
    zsmul_one_injective (he.trans (one_smul ℤ _).symm)
  rcases (b.comp_right hθ).exists_rearrangement hl hx with
    h₁ | ⟨d, ψ₁, _, L₁, j₁, q₂, l', h₁, h₂, h₃, h₄, h₅, h₆⟩
  · have h₂ := eq_zero_iff_isNull.2 (h₁.comp_left r)
    rw [hr] at h₂
    exact absurd (hone 0 (by rw [zero_smul, h₂])) (by omega)
  have h₇ : Att (Sph (n + 3)) (wedge (Sph (n + 2)) K y) x L₁ j₁ := by
    obtain ⟨e, he⟩ := exists_eq_zsmul_one (r ⊚ ψ₁)
    have h₈ : d * e = 1 := hone _ (by rw [mul_smul, ← he, ← comp_zsmul, ← h₄, hr])
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h₈ with rfl | rfl
    · rwa [h₄, one_smul]
    · rw [h₄, neg_smul, one_smul]
      exact h₁.neg
  have h₈ : Att (Sph (n + 3)) (wedge (Sph (n + 2)) K y) (wedgeInl (Sph (n + 2)) K y ⊚ c) L₁
      (j₁ ⊚ α') := h₇.left hα rfl
  rw [← hcA (finite_wedge hK)] at h₈
  have h₉ := h₂.comp_right (isSimple_wedge_cone hK hy h₈)
  rw [comp_assoc, hα₁, ← comp_assoc, h₃, hF] at h₉
  exact ⟨l', h₉, h₅, h₆⟩

/-- **Cancelling cells.** Let `|Z|` arise from `|K|` by attaching cells of dimension at least
`n + 2`, the first one of dimension `n + 2`. If `q` is injective on classes of maps of complexes of
dimension at most `n + 1` and surjective for dimension at most `n + 2`, then `q` also arises by
attaching a smaller number of cells of dimension at least `n + 2`. -/
theorem Built.cancel {n : ℕ} (k : ℕ) : ∀ {α : Type} {K : PreAbstractSimplicialComplex α}
    {q : Cls (Poly K) (Poly Z)} {l : List ℕ} [SimplyConnectedSpace (Poly K)]
    [SimplyConnectedSpace (Poly Z)] (_ : Built Z K q ((n + 2) :: l)) (_ : ∀ m ∈ l, n + 2 ≤ m)
    (_ : ReflectsNull q (n + 2)) (_ : Lifts q (n + 3)) (_ : l.length = k),
    ∃ l', Built Z K q l' ∧ l'.length ≤ l.length ∧ ∀ m ∈ l', n + 2 ≤ m := by
  induction k with
  | zero =>
    intro α K q l _ _ h hl hq hq' hk
    obtain rfl := List.length_eq_zero_iff.1 hk
    obtain ⟨l', -, h, -⟩ := h.cancel_aux (by simp) hq hq'
    simp at h
  | succ k ih =>
    intro α K q l _ _ h hl hq hq' hk
    by_cases hmem : n + 2 ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
      cases h with
      | @cons _ _ _ L _ _ ψ j q₁ _ a b h =>
      subst h
      have : SimplyConnectedSpace (Poly L) := a.simplyConnectedSpace (by omega)
      have hlen : (l₁ ++ l₂).length = k := by simp at hk ⊢; omega
      have hq₁ : ReflectsNull q₁ (n + 2) := fun T hT θ hθ => by
        obtain ⟨θ', rfl⟩ := a.exists_lift hT θ
        exact (hq T hT θ' (by rwa [comp_assoc])).comp_left j
      have hq₂ : Lifts q₁ (n + 3) := fun T hT θ => by
        obtain ⟨θ', hθ'⟩ := hq' T hT θ
        exact ⟨j ⊚ θ', by rw [← comp_assoc, hθ']⟩
      obtain ⟨l', h₁, h₂, h₃⟩ := ih (b.toHead fun m hm => hl m (by simp [hm]))
        (fun m hm => hl m (by simp at hm ⊢; tauto)) hq₁ hq₂ hlen
      refine ⟨(n + 2) :: l', .cons a h₁ rfl, ?_, ?_⟩
      · rw [hk, List.length_cons]
        exact Nat.succ_le_succ (h₂.trans hlen.le)
      · rintro m (_ | ⟨_, hm⟩)
        · exact le_rfl
        · exact h₃ m hm
    · obtain ⟨l', h₁, h₂, h₃⟩ := h.cancel_aux (fun m hm => Nat.lt_of_le_of_ne (hl m hm)
        fun h => hmem (h ▸ hm)) hq hq'
      exact ⟨l', h₁, by omega, fun m hm => (Nat.le_succ _).trans (h₃ m hm)⟩

/-- A nonempty list has a smallest entry. -/
theorem exists_min {l : List ℕ} (hl : l ≠ []) : ∃ k l₁ l₂, l = l₁ ++ k :: l₂ ∧ ∀ m ∈ l, k ≤ m := by
  obtain ⟨k, hk, hmin⟩ := l.toFinset.exists_min_image id (List.toFinset_nonempty_iff _ |>.2 hl)
  obtain ⟨l₁, l₂, h⟩ := List.append_of_mem (List.mem_toFinset.1 hk)
  exact ⟨k, l₁, l₂, h, fun m hm => hmin m (List.mem_toFinset.2 hm)⟩

/-- **Homotopy equivalences given by attaching cells are simple** if the complexes are simply
connected. -/
theorem Built.isSimple [SimplyConnectedSpace (Poly K)] (hq : IsEquiv q) (h : Built Z K q l) :
    IsSimple K Z q := by
  have : SimplyConnectedSpace (Poly Z) := by
    obtain ⟨e, -⟩ := hq.nonempty
    exact e.symm.simplyConnectedSpace
  obtain ⟨q', hq₁, hq₂⟩ := id hq
  have hR : ∀ m, ReflectsNull q m := fun m τ _ T _ θ hθ => by
    have := hθ.comp_left q'
    rwa [comp_comp_eq hq₁, one_comp] at this
  have hL : ∀ m, Lifts q m := fun m τ _ T _ θ => ⟨q' ⊚ θ, by rw [comp_comp_eq hq₂, one_comp]⟩
  induction hN : (l.filter (· < 2)).length using Nat.strong_induction_on generalizing l with
  | _ N ihN =>
  induction hk : l.length using Nat.strong_induction_on generalizing l with
  | _ k ihk =>
  rcases eq_or_ne l [] with rfl | hne
  · cases h with
    | nil h => exact h
  obtain ⟨k₀, l₁, l₂, rfl, hmin⟩ := exists_min hne
  have h₁ := h.toHead fun m hm => hmin m (by simp [hm])
  have hmem : ∀ m ∈ l₁ ++ l₂, k₀ ≤ m := fun m hm => hmin m (by simp at hm ⊢; tauto)
  rcases Nat.lt_or_ge k₀ 2 with h₂ | h₂
  · refine ihN _ ?_ (h₁.trade (by omega)) rfl
    rw [← hN]
    have h₃ : ¬ k₀ + 2 < 2 := by omega
    simp only [List.filter_append, List.filter_cons, List.length_append, h₂, h₃, decide_true,
      decide_false, ite_true, List.length_cons, List.filter_nil]
    simp
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h₂
    obtain ⟨l', h₃, h₄, h₅⟩ := h₁.cancel _ hmem (hR _) (hL _) rfl
    refine ihk l'.length ?_ h₃ ?_ rfl
    · rw [← hk]
      simp at h₄ ⊢
      omega
    · have h₆ : ∀ l : List ℕ, (∀ m ∈ l, n + 2 ≤ m) → l.filter (· < 2) = [] := fun l hl =>
        List.filter_eq_nil_iff.2 fun m hm => by
          have := hl m hm
          simp only [decide_eq_true_eq]
          omega
      rw [← hN, h₆ _ h₅, h₆ _ hmin]

end TopComb.SimpleHomotopy
