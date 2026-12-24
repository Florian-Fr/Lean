module

public import TopComb.HomPlus.ArcRepresentatives
public import TopComb.HomPlus.FirstPageFull

/-!
# The differential `d₁` on the classes `[σ_V^S]`

Let `S` be a proper subset of the vertices of `C_m` with `p + 1` elements, and let `V ⊆ S` be a set
of representatives of `t` arcs of `S`. The cochain `σ_V^S` represents an element of `E₁^{p,t(n-2)}`
of the spectral sequence for `Hom₊(C_m, K_n)`.

* `JoinComplex.d_arcCochainClass`: `d₁[σ_V^S] = ∑_w (-1)^{|{u ∈ S | u < w}| + n |{u ∈ V | u < w}|}
  [σ_V^{S ∪ w}]`, where the sum is taken over all vertices `w ∉ S`. This also holds for
  `|S| = m - 1`.
* `JoinComplex.arcCochainClass_eq_zero`: for `S ≠ V(C_m)` the class is zero if two elements of `V`
  belong to the same arc of `S`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: display (20.8), p. 357, and
  displays (20.19) and (20.20), p. 371.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

variable {m : ℕ} [NeZero m] {n : ℕ} {R : Type} [CommRing R] {M : ModuleCat.{0} R} {ω : Fin n}
  {S V : Finset (Fin m)} {p t N : ℕ}

omit [NeZero m] in
/-- The cells on which `σ_V^S` is not zero have the size `|S| + |V| (n - 2)`. -/
theorem size_of_arcCochain_ne_zero {M : Type*} [AddCommGroup M] {L : JoinComplex (Fin m) (Fin n)}
    (hn : 2 ≤ n) (hV : V ⊆ S) (x : M) {η : Fin m → Finset (Fin n)}
    (h : arcCochain L S ω V x η ≠ 0) : size η = #S + #V * (n - 2) := by
  have h₁ : η ∈ L ∧ supp η = S := by
    by_contra h'
    exact h (supported_arcCochain _ _ η h')
  have h₂ : IsPattern S V (fun _ => univ.erase ω) η := by
    by_contra h'
    exact h (patternCochain_of_not x h')
  have h₃ : ∑ v ∈ S \ V, #(η v) = #(S \ V) := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun v hv => h₂.2 v (mem_sdiff.1 hv).1 (mem_sdiff.1 hv).2
  have h₄ : ∑ v ∈ V, #(η v) = #V * (n - 1) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun v hv => ?_
    rw [h₂.1 v hv, card_univ_erase, Fintype.card_fin]
  rw [size_eq_sum_supp, h₁.2, ← sum_sdiff hV, h₃, h₄, card_sdiff_of_subset hV]
  have := card_le_card hV
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by omega⟩
  rw [show l + 2 - 1 = l + 1 by omega, show l + 2 - 2 = l by omega, mul_add]
  omega

variable (R M ω S V N) in
/-- The cochain `σ_V^S(x)` of degree `N`. -/
def arcCocycle : M →ₗ[R] ((cyclePlus m (Fin n)).Cell N → M) where
  toFun x η := arcCochain (cyclePlus m (Fin n)) S ω V x η.1
  map_add' x y := funext fun η => by rw [map_add]; rfl
  map_smul' r x := funext fun η => by
    by_cases h : IsPattern S V (fun _ => univ.erase ω) η.1
    · by_cases hS : supp η.1 = S
      · rw [Pi.smul_apply, arcCochain, patternCochain_of_pattern _ η.2.1 hS h,
          patternCochain_of_pattern _ η.2.1 hS h, RingHom.id_apply]
      · rw [Pi.smul_apply, supported_arcCochain _ _ _ fun h' => hS h'.2,
          supported_arcCochain _ _ _ fun h' => hS h'.2, smul_zero]
    · rw [Pi.smul_apply, arcCochain, patternCochain_of_not _ h, patternCochain_of_not _ h,
        smul_zero]

omit [NeZero m] in
theorem valueAt_arcCocycle (hn : 2 ≤ n) (hV : V ⊆ S) (hS : #S = p + 1) (ht : #V = t)
    (hN : p + t * (n - 2) = N) (x : M) :
    valueAt (arcCocycle R M ω S V N x) =
      arcCochain (cyclePlus m (Fin n)) S ω V x := by
  refine valueAt_comp_val (f := arcCochain (cyclePlus m (Fin n)) S ω V x) fun η hη => ?_
  by_contra h
  refine hη ⟨?_, ?_⟩
  · by_contra h'
    exact h (supported_arcCochain _ _ η fun h'' => h' h''.1)
  · rw [size_of_arcCochain_ne_zero hn hV x h, hS, ht]
    omega

omit [NeZero m] in
theorem hasLevel_arcCochain (hS : #S = p + 1) (x : M) :
    HasLevel (cyclePlus m (Fin n)) (p + 1) (arcCochain (cyclePlus m (Fin n)) S ω V x) :=
  fun η h => supported_arcCochain _ _ η fun h' => h ⟨h'.1, by rw [h'.2, hS]⟩

omit [NeZero m] in
theorem cut_arcCochain_of_ne {S' : Finset (Fin m)} (h : S' ≠ S) (x : M) :
    cut (cyclePlus m (Fin n)) S' (arcCochain (cyclePlus m (Fin n)) S ω V x) = 0 := by
  funext η
  by_cases hη : η ∈ cyclePlus m (Fin n) ∧ supp η = S'
  · rw [cut_of_mem hη.1 hη.2]
    exact supported_arcCochain _ _ η fun h' => h (hη.2.symm.trans h'.2)
  · exact cut_of_not hη _

theorem arcCocycle_mem_natZ (hm : 2 ≤ m) (hn : 2 ≤ n) (hV : V ⊆ S)
    (hV' : ∀ v ∈ V, v - 1 ∈ S ∨ v + 1 ∈ S) (hS : #S = p + 1) (ht : #V = t)
    (hN : p + t * (n - 2) = N) (x : M) : arcCocycle R M ω S V N x ∈
      CochainFiltration.natZ (suppFiltration R (cyclePlus m (Fin n)) M) 1 p N := by
  refine mem_natZ_one_iff.2 ?_
  rw [valueAt_arcCocycle hn hV hS ht hN]
  have hl := hasLevel_arcCochain (ω := ω) (V := V) hS x
  refine ⟨fun η hη => hl η fun h => by omega, fun η hη => ?_⟩
  have h₀ : level (p + 1) (cellCob (cyclePlus m (Fin n))
      (arcCochain (cyclePlus m (Fin n)) S ω V x)) = 0 := by
    refine (hasLevel_level_cellCob _).ext hasLevel_zero fun S' hS' => ?_
    rw [level_cut hS', cut_cellCob, map_zero]
    by_cases h : S' = S
    · rw [h, suppCob_arcCochain_cyclePlus hm hV' x]
    · funext η
      by_cases hη : η ∈ cyclePlus m (Fin n) ∧ supp η = S'
      swap
      · exact suppCob_of_not hη _
      rw [suppCob_apply hη.1 hη.2]
      refine sum_eq_zero fun u _ => sum_eq_zero fun w _ => ?_
      rw [supported_arcCochain _ _ _ fun h' => ?_, smul_zero]
      refine h (eq_of_subset_of_card_le ?_ (by rw [hS, hS'])).symm
      rw [← h'.2, ← hη.2]
      exact supp_eraseAt_subset η u w
  rw [cellCob_eq_level_add_level hl, h₀, zero_add]
  exact level_of_ne (by omega) _

variable (R M ω) in
/-- **The class `[σ_V^S(x)]`** in `E₁^{p,t(n-2)}` for the complex `Hom₊(C_m, K_n)`, where
`|S| = p + 1` and `V ⊆ S` has `t` elements with a neighbour in `S`. The number `N` is the degree
`p + t (n - 2)` of the cochain. -/
def arcCochainClass (hm : 2 ≤ m) (hn : 2 ≤ n) (hV : V ⊆ S) (hV' : ∀ v ∈ V, v - 1 ∈ S ∨ v + 1 ∈ S)
    (hS : #S = p + 1) (ht : #V = t) (hN : p + t * (n - 2) = N) :
    M →ₗ[R] ((suppSS R (cyclePlus m (Fin n)) M).spectralSequence.page 1).X
      ((p : ℤ), ((t * (n - 2) : ℕ) : ℤ)) :=
  firstClass (N := N) R (cyclePlus m (Fin n)) M (by exact_mod_cast hN) ∘ₗ
    (arcCocycle R M ω S V N).codRestrict _ fun x => arcCocycle_mem_natZ hm hn hV hV' hS ht hN x

/-- The class `[σ_V^S(x)]` is zero if and only if `σ_V^S(x)` is a coboundary on the cells with
support `S`. -/
theorem arcCochainClass_eq_zero_iff (hm : 2 ≤ m) (hn : 2 ≤ n) (hV : V ⊆ S)
    (hV' : ∀ v ∈ V, v - 1 ∈ S ∨ v + 1 ∈ S) (hS : #S = p + 1) (ht : #V = t)
    (hN : p + t * (n - 2) = N) (x : M) :
    arcCochainClass R M ω hm hn hV hV' hS ht hN x = 0 ↔
      Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω V x) 0 := by
  refine (firstClass_eq_zero_iff _ _ _).trans ?_
  have hs : Supported (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω V x) :=
    supported_arcCochain _ _
  have hl := hasLevel_arcCochain (ω := ω) (V := V) hS x
  rw [valueAt_arcCocycle hn hV hS ht hN, hl.level_eq, levelCohomologous_iff hl hasLevel_zero]
  constructor
  · intro h
    have := h S hS
    rwa [cut_eq_self hs, map_zero] at this
  · intro h S' hS'
    rw [map_zero]
    by_cases h' : S' = S
    · rw [h', cut_eq_self hs]
      exact h
    · rw [cut_arcCochain_of_ne h']
      exact .refl _

/-- The class `[σ_V^S(x)]` is zero if two elements of `V` belong to the same arc of `S`. -/
theorem arcCochainClass_eq_zero (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n) (hS₀ : S ≠ univ)
    (hV : V ⊆ S) (hV' : ∀ v ∈ V, v - 1 ∈ S ∨ v + 1 ∈ S) (hS : #S = p + 1) (ht : #V = t)
    (hN : p + t * (n - 2) = N) (hinj : ¬ Set.InjOn (arcRoot S) V) (x : M) :
    arcCochainClass R M ω hm (by omega) hV hV' hS ht hN x = 0 :=
  (arcCochainClass_eq_zero_iff hm _ hV hV' hS ht hN x).2
    (cohomologous_zero_of_not_injOn hm hn hω hS₀ hV hV' hinj M x)

/-- **The first differential on the classes `[σ_V^S]`**: the sum is taken over all vertices
`w ∉ S`, and the sign has the exponent `|{u ∈ S | u < w}| + n |{u ∈ V | u < w}|`. The set `S` may
have `m - 1` elements. -/
theorem d_arcCochainClass (hm : 2 ≤ m) (hn : 2 ≤ n) (hV : V ⊆ S)
    (hV' : ∀ v ∈ V, v - 1 ∈ S ∨ v + 1 ∈ S) (hS : #S = p + 1) (ht : #V = t)
    (hN : p + t * (n - 2) = N) (hN' : p + 1 + t * (n - 2) = N + 1) (x : M) :
    ((suppSS R (cyclePlus m (Fin n)) M).spectralSequence.page 1).d
        ((p : ℤ), ((t * (n - 2) : ℕ) : ℤ)) (((p + 1 : ℕ) : ℤ), ((t * (n - 2) : ℕ) : ℤ))
        (arcCochainClass R M ω hm hn hV hV' hS ht hN x) =
      ∑ w : {w : Fin m // w ∉ S}, (-1 : ℤ) ^ enlargeExponent n S V w.1 •
        arcCochainClass (S := insert w.1 S) (p := p + 1) R M ω hm hn
          (hV.trans (subset_insert _ _))
          (fun v hv => (hV' v hv).imp (mem_insert_of_mem ·) (mem_insert_of_mem ·))
          (by rw [card_insert_of_notMem w.2, hS]) ht hN' x := by
  have h₀ : (p : ℤ) + (t * (n - 2) : ℕ) = N := by exact_mod_cast hN
  have h₁ : (p : ℤ) + 1 + (t * (n - 2) : ℕ) = (N + 1 : ℕ) := by exact_mod_cast hN'
  have h₂ : ((p + 1 : ℕ) : ℤ) + (t * (n - 2) : ℕ) = (N + 1 : ℕ) := by exact_mod_cast hN'
  have hx := arcCocycle_mem_natZ (ω := ω) (R := R) hm hn hV hV' hS ht hN x
  refine (CochainFiltration.page_d_natClass suppFiltration_anti d_mem_suppFiltration zero_le_one
    h₀ h₁ ⟨_, hx⟩).trans ?_
  have hd := CochainFiltration.d_mem_natZ hx
  have hw : ∀ w : {w : Fin m // w ∉ S}, arcCocycle R M ω (insert w.1 S) V (N + 1) x ∈
      CochainFiltration.natZ (suppFiltration R (cyclePlus m (Fin n)) M) 1 ((p + 1 : ℕ) : ℤ)
        (N + 1) := fun w =>
    arcCocycle_mem_natZ hm hn (hV.trans (subset_insert _ _))
      (fun v hv => (hV' v hv).imp (mem_insert_of_mem ·) (mem_insert_of_mem ·))
      (by rw [card_insert_of_notMem w.2, hS]) ht hN' x
  have hsum : (∑ w : {w : Fin m // w ∉ S}, (-1 : ℤ) ^ enlargeExponent n S V w.1 •
        arcCocycle R M ω (insert w.1 S) V (N + 1) x) ∈
      CochainFiltration.natZ (suppFiltration R (cyclePlus m (Fin n)) M) 1 ((p + 1 : ℕ) : ℤ)
        (N + 1) := Submodule.sum_mem _ fun w _ => zsmul_mem (hw w) _
  have hrhs : firstClass R (cyclePlus m (Fin n)) M h₂ ⟨_, hsum⟩ =
      ∑ w : {w : Fin m // w ∉ S}, (-1 : ℤ) ^ enlargeExponent n S V w.1 •
        firstClass R (cyclePlus m (Fin n)) M h₂ ⟨_, hw w⟩ := by
    rw [← sum_congr rfl fun w _ => map_zsmul (firstClass R (cyclePlus m (Fin n)) M h₂) _ _,
      ← map_sum]
    refine congrArg _ (Subtype.ext ?_)
    rw [Submodule.coe_sum]
    rfl
  refine Eq.trans ?_ hrhs
  have key : ∀ (y z : (cyclePlus m (Fin n)).Cell (N + 1) → M)
      (hy : y ∈ CochainFiltration.natZ (suppFiltration R (cyclePlus m (Fin n)) M) 1
        ((p + 1 : ℕ) : ℤ) (N + 1))
      (hz : z ∈ CochainFiltration.natZ (suppFiltration R (cyclePlus m (Fin n)) M) 1
        ((p + 1 : ℕ) : ℤ) (N + 1)),
      y = coboundary R (cyclePlus m (Fin n)) M N (arcCocycle R M ω S V N x) →
      z = ∑ w : {w : Fin m // w ∉ S}, (-1 : ℤ) ^ enlargeExponent n S V w.1 •
        arcCocycle R M ω (insert w.1 S) V (N + 1) x →
      firstClass R (cyclePlus m (Fin n)) M h₂ ⟨y, hy⟩ =
        firstClass R (cyclePlus m (Fin n)) M h₂ ⟨z, hz⟩ := by
    rintro y z hy hz h₃ h₄
    refine firstClass_congr h₂ hy hz fun η hη => ?_
    have h₅ : valueAt z η = ∑ w : {w : Fin m // w ∉ S}, (-1 : ℤ) ^ enlargeExponent n S V w.1 •
        arcCochain (cyclePlus m (Fin n)) (insert w.1 S) ω V x η := by
      rw [h₄]
      by_cases h : η ∈ cyclePlus m (Fin n) ∧ size η = N + 1 + 1
      · rw [valueAt, dite_eq_left h, Finset.sum_apply]
        rfl
      · rw [valueAt_of_not _ h]
        refine (sum_eq_zero fun w _ => ?_).symm
        have h₆ := congrFun (valueAt_arcCocycle (R := R) (ω := ω) (M := M) hn
          (hV.trans (subset_insert w.1 S)) (by rw [card_insert_of_notMem w.2, hS]) ht hN' x) η
        rw [← h₆, valueAt_of_not _ h, smul_zero]
    rw [h₅, h₃, valueAt_coboundary, valueAt_arcCocycle hn hV hS ht hN]
    by_cases hL : η ∈ cyclePlus m (Fin n)
    swap
    · rw [cellCob_of_notMem hL]
      refine (sum_eq_zero fun w _ => ?_).symm
      rw [supported_arcCochain _ _ _ fun h => hL h.1, smul_zero]
    by_cases hw' : ∃ w : {w : Fin m // w ∉ S}, supp η = insert w.1 S
    · obtain ⟨w, hw'⟩ := hw'
      rw [sum_eq_single_of_mem w (mem_univ w) fun u _ hu => ?_]
      · rw [cellCob_of_mem hL, ← cut_of_mem hL hw' (totalCob _ _ _ _),
          cut_totalCob_arcCochain hn w.2 hV]
        rfl
      · rw [supported_arcCochain _ _ _ fun h => hu (Subtype.ext ?_), smul_zero]
        have h₇ : u.1 ∈ insert w.1 S := by
          rw [← hw', h.2]
          exact mem_insert_self _ _
        exact (mem_insert.1 h₇).resolve_right u.2
    · rw [cellCob_of_mem hL, totalCob_apply]
      refine (sum_eq_zero fun u _ => sum_eq_zero fun c _ => ?_).trans
        (sum_eq_zero fun w _ => ?_).symm
      · rw [supported_arcCochain _ _ _ fun h => hw' ?_, smul_zero]
        have hsub : S ⊆ supp η := h.2 ▸ supp_eraseAt_subset η u c
        obtain ⟨w, hw₁⟩ := card_eq_one.1 (show #(supp η \ S) = 1 by
          rw [card_sdiff_of_subset hsub, hη, hS]
          omega)
        refine ⟨⟨w, (mem_sdiff.1 (hw₁ ▸ mem_singleton_self w)).2⟩, ?_⟩
        rw [insert_eq, ← hw₁, sdiff_union_of_subset hsub]
      · rw [supported_arcCochain _ _ _ fun h => hw' ⟨w, h.2⟩, smul_zero]
  exact key _ _ hd hsum (cochainComplex_d_apply _) rfl

end TopComb.JoinComplex
