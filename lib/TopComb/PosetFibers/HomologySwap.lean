module

public import TopComb.CohenMacaulay.Homology

/-!
# Exchanging a subcomplex for a cone: homology

Let a simplicial complex be the union of two subcomplexes `Y` and `K` with intersection `L`, and let
`C` be a cone over `L` whose apex is not a vertex of `Y`. If the inclusion of the chains of `L` into
the chains of `K` is null-homotopic, then

`H̃_d(Y ∪ K) ≅ H̃_d(Y ∪ C) × H̃_d(K)`

for all `d`, with coefficients in any commutative ring. The complexes are given by families of
finite sets that are closed under subsets and contain the empty set, hence the chains are
augmented.

* `TopComb.SetChain.IsChainNull`: a null-homotopy of the inclusion of the chains.
* `TopComb.SetChain.nonempty_redHom_equiv_swap`: the isomorphism.
* `TopComb.SetChain.IsChainNull.exists_join`: if `h` is a null-homotopy for `L` and `K`, there is
  one for the joins of `L` and `K` with a simplex; it respects the faces of the simplex.
* `TopComb.SetChain.nonempty_redHom_equiv_swap_join`: the exchange of a join.
-/

@[expose] public section

noncomputable section

open Finset Finsupp

namespace TopComb.SetChain

variable {α : Type*} [LinearOrder α] {R : Type*} [CommRing R]

/-- The operator `h` is a null-homotopy of the inclusion of the chains of `L` into those of `K`:
`h s` is a chain of `K` with `∂ h s = s - h ∂ s` for all faces `s` of `L`. -/
def IsChainNull (R : Type*) [CommRing R] (L K : Set (Finset α)) (h : Finset α → Finset α →₀ R) :
    Prop :=
  ∀ s ∈ L, supp R K (s.card + 1) (h s) ∧
    bd R (h s) = single s 1 - linearCombination R h (bdFace R s)

section Null

variable {L K : Set (Finset α)} {h : Finset α → Finset α →₀ R}

theorem IsChainNull.supp_apply (hh : IsChainNull R L K h) {n : ℕ} {c : Finset α →₀ R}
    (hc : supp R L n c) : supp R K (n + 1) (linearCombination R h c) := by
  rw [linearCombination_apply]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  obtain ⟨hs, hsn⟩ := (supp_iff R).1 hc s (Finsupp.mem_support_iff.1 hs)
  exact hsn ▸ (hh s hs).1

theorem IsChainNull.bd_apply (hh : IsChainNull R L K h) {n : ℕ} {c : Finset α →₀ R}
    (hc : supp R L n c) : bd R (linearCombination R h c) =
      c - linearCombination R h (bd R c) := by
  have hle : Finsupp.supported R R (faces L n) ≤ LinearMap.eqLocus
      (bd R ∘ₗ linearCombination R h)
      (LinearMap.id - linearCombination R h ∘ₗ bd R) := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, ⟨hs, -⟩, rfl⟩
    change bd R (linearCombination R h (single s 1)) =
      single s 1 - linearCombination R h (bd R (single s 1))
    rw [linearCombination_single, one_smul, bd_single_one, (hh s hs).2]
  exact hle hc

end Null

/-! ### Maps of the reduced homology -/

/-- The map of the reduced homology that is induced by a linear map of the chains that maps cycles
to cycles and boundaries to boundaries. -/
def redHomLift {β : Type*} [LinearOrder β] {S : Set (Finset α)} {T : Set (Finset β)} {d : ℕ}
    (φ : (Finset α →₀ R) →ₗ[R] (Finset β →₀ R))
    (h₁ : ∀ z ∈ cycles R S d, φ z ∈ cycles R T d)
    (h₂ : boundaries R S d ≤ (boundaries R T d).comap φ) : RedHom R S d →ₗ[R] RedHom R T d :=
  ((boundaries R S d).mapQ (boundaries R T d) φ h₂).restrict fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨φ z, h₁ z hz, rfl⟩

theorem redHomLift_homClass {β : Type*} [LinearOrder β] {S : Set (Finset α)}
    {T : Set (Finset β)} {d : ℕ} (φ : (Finset α →₀ R) →ₗ[R] (Finset β →₀ R))
    (h₁ : ∀ z ∈ cycles R S d, φ z ∈ cycles R T d)
    (h₂ : boundaries R S d ≤ (boundaries R T d).comap φ) (z : cycles R S d) :
    redHomLift φ h₁ h₂ (homClass R S d z) = homClass R T d ⟨φ z, h₁ z z.2⟩ := rfl

/-! ### The part of a chain without a given vertex -/

/-- The part of a chain on the faces that do not contain `q`. -/
def dropVertex (R : Type*) [CommRing R] (q : α) : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R) where
  toFun c := c.filter (q ∉ ·)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem dropVertex_apply (q : α) (c : Finset α →₀ R) (s : Finset α) :
    dropVertex R q c s = if q ∈ s then 0 else c s := by
  change c.filter (q ∉ ·) s = _
  rw [Finsupp.filter_apply]
  split_ifs <;> simp_all

/-- A chain on faces that contain `q` is the cone over its boundary. -/
theorem cone_bd_of_forall_mem {q : α} {c : Finset α →₀ R} (hc : ∀ s, c s ≠ 0 → q ∈ s) :
    cone R q (bd R c) = c := by
  have hle : Finsupp.supported R R {s : Finset α | q ∈ s} ≤
      LinearMap.eqLocus (cone R q ∘ₗ bd R) LinearMap.id := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    change cone R q (bd R (single s 1)) = single s 1
    rw [bd_single_one, cone_bdFace_of_mem R hs]
  exact hle ((Finsupp.mem_supported _ _).2 fun s hs => hc s (Finsupp.mem_support_iff.1 hs))

theorem mem_of_sub_dropVertex {q : α} {c : Finset α →₀ R} (s : Finset α)
    (hs : (c - dropVertex R q c) s ≠ 0) : q ∈ s := by
  by_contra h
  rw [Finsupp.sub_apply, dropVertex_apply, ite_eq_right h, sub_self] at hs
  exact hs rfl

section Swap

variable {Y K C L : Set (Finset α)} {q : α} {h : Finset α → Finset α →₀ R} {d : ℕ}

omit [LinearOrder α] in
theorem supp_mono_set {S T : Set (Finset α)} (hST : S ⊆ T) {n : ℕ} {c : Finset α →₀ R}
    (hc : supp R S n c) : supp R T n c := by
  rw [supp_iff] at *
  exact fun s hs => ⟨hST (hc s hs).1, (hc s hs).2⟩

omit [LinearOrder α] in
theorem supp_inter {S T : Set (Finset α)} {n : ℕ} {c : Finset α →₀ R}
    (hS : supp R S n c) (hT : supp R T n c) : supp R (S ∩ T) n c := by
  rw [supp_iff] at *
  exact fun s hs => ⟨⟨(hS s hs).1, (hT s hs).1⟩, (hS s hs).2⟩

/-- **Exchanging a subcomplex for a cone.** Let `Y`, `K` and `L` be families of finite sets that are
closed under subsets with `Y ∩ K = L`, and let `C` be the cone over `L` with an apex `q` that is not
a vertex of `Y`. If the inclusion of the chains of `L` into those of `K` is null-homotopic, then
`H̃_d(Y ∪ K) ≅ H̃_d(Y ∪ C) × H̃_d(K)`. -/
theorem nonempty_redHom_equiv_swap (hY : ∀ s ∈ Y, ∀ t ⊆ s, t ∈ Y) (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K)
    (hYK : Y ∩ K = L) (hC : ∀ s, s ∈ C ↔ s.erase q ∈ L) (hqY : ∀ s ∈ Y, q ∉ s)
    (hh : IsChainNull R L K h) :
    Nonempty (RedHom R (Y ∪ K) d ≃ₗ[R] RedHom R (Y ∪ C) d × RedHom R K d) := by
  have hLY : L ⊆ Y := hYK ▸ Set.inter_subset_left
  have hLK : L ⊆ K := hYK ▸ Set.inter_subset_right
  have hL : ∀ s ∈ L, ∀ t ⊆ s, t ∈ L := by
    rw [← hYK]
    exact fun s hs t ht => ⟨hY s hs.1 t ht, hK s hs.2 t ht⟩
  have hCd : ∀ s ∈ C, ∀ t ⊆ s, t ∈ C := fun s hs t ht =>
    (hC t).2 (hL _ ((hC s).1 hs) _ (Finset.erase_subset_erase q ht))
  have hLC : L ⊆ C := fun s hs => (hC s).2 (hL s hs _ (Finset.erase_subset _ _))
  have hCL : ∀ s ∈ C, q ∉ s → s ∈ L := fun s hs hq => by
    rw [← Finset.erase_eq_of_notMem hq]
    exact (hC s).1 hs
  have hXd : ∀ s ∈ Y ∪ C, ∀ t ⊆ s, t ∈ Y ∪ C := fun s hs t ht =>
    hs.imp (fun hs => hY s hs t ht) fun hs => hCd s hs t ht
  -- the two parts of a chain of `Y ∪ C`
  have hdropY {n : ℕ} {c : Finset α →₀ R} (hc : supp R (Y ∪ C) n c) :
      supp R Y n (dropVertex R q c) := by
    rw [supp_iff] at hc ⊢
    intro s hs
    rw [dropVertex_apply] at hs
    split_ifs at hs with hq
    · exact (hs rfl).elim
    · exact ⟨(hc s hs).1.elim id fun h => hLY (hCL s h hq), (hc s hs).2⟩
  have hdropC {n : ℕ} {c : Finset α →₀ R} (hc : supp R (Y ∪ C) n c) :
      supp R C n (c - dropVertex R q c) := by
    rw [supp_iff] at hc ⊢
    intro s hs
    have hq := mem_of_sub_dropVertex s hs
    rw [Finsupp.sub_apply, dropVertex_apply, ite_eq_left hq, sub_zero] at hs
    exact ⟨(hc s hs).1.resolve_left fun h => hqY s h hq, (hc s hs).2⟩
  have hdropL {n : ℕ} {c : Finset α →₀ R} (hc : supp R C n c) :
      supp R L n (dropVertex R q c) := by
    rw [supp_iff] at hc ⊢
    intro s hs
    rw [dropVertex_apply] at hs
    split_ifs at hs with hq
    · exact (hs rfl).elim
    · exact ⟨hCL s (hc s hs).1 hq, (hc s hs).2⟩
  -- for a cycle of `Y ∪ C`, the boundary of the part in `Y` lies in `L`
  have hbdL {z : Finset α →₀ R} (hz : z ∈ cycles R (Y ∪ C) d) :
      supp R L d (bd R (dropVertex R q z)) := by
    have h₁ := supp_bd R hY (hdropY hz.1)
    have h₂ := supp_bd R hCd (hdropC hz.1)
    have h₃ : bd R (z - dropVertex R q z) = -bd R (dropVertex R q z) := by
      rw [map_sub, show bd R z = 0 from hz.2, zero_sub]
    rw [h₃] at h₂
    have h₄ : supp R C d (bd R (dropVertex R q z)) := by
      have := Submodule.neg_mem _ h₂
      rwa [neg_neg] at this
    refine (supp_iff R).2 fun s hs => ?_
    exact ⟨hCL s ((supp_iff R).1 h₄ s hs).1 (hqY s ((supp_iff R).1 h₁ s hs).1),
      ((supp_iff R).1 h₁ s hs).2⟩
  let H := linearCombination R h
  -- the map from the chains of `Y ∪ C` to those of `Y ∪ K`
  let Φ : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R) :=
    dropVertex R q - H ∘ₗ bd R ∘ₗ dropVertex R q
  have hΦ (c : Finset α →₀ R) :
      Φ c = dropVertex R q c - H (bd R (dropVertex R q c)) := rfl
  have hΦ₁ : ∀ z ∈ cycles R (Y ∪ C) d, Φ z ∈ cycles R (Y ∪ K) d := by
    intro z hz
    refine ⟨Submodule.sub_mem _ (supp_mono_set Set.subset_union_left (hdropY hz.1))
      (supp_mono_set Set.subset_union_right (hh.supp_apply (hbdL hz))), ?_⟩
    change bd R (Φ z) = 0
    rw [hΦ, map_sub, hh.bd_apply (hbdL hz), bd_bd, map_zero, sub_zero, sub_self]
  have hΦ₂ : boundaries R (Y ∪ C) d ≤ (boundaries R (Y ∪ K) d).comap Φ := by
    rintro _ ⟨x, hx, rfl⟩
    set y := dropVertex R q x with hy
    set w := x - y with hw
    set l := dropVertex R q (bd R w) with hl
    have hwC : supp R C (d + 2) w := hdropC hx
    have hlL : supp R L (d + 1) l := hdropL (supp_bd R hCd hwC)
    have hyY : supp R Y (d + 2) y := hdropY hx
    have hdy : dropVertex R q (bd R y) = bd R y := by
      refine Finsupp.ext fun s => ?_
      rw [dropVertex_apply]
      split_ifs with hq
      · by_contra hs
        exact hqY s ((supp_iff R).1 (supp_bd R hY hyY) s (Ne.symm hs)).1 hq
      · rfl
    have hdrop : dropVertex R q (bd R x) = bd R y + l := by
      rw [hl, hw, map_sub, map_sub, hdy]
      abel
    -- `w` is the cone over `l`
    have hwl : w = cone R q l := by
      have h₁ : cone R q (bd R w) = w := cone_bd_of_forall_mem mem_of_sub_dropVertex
      have h₂ : cone R q (bd R w - l) = 0 := by
        have := cone_bd_of_forall_mem (R := R) (q := q) (c := bd R w - l) mem_of_sub_dropVertex
        rw [← this, cone_cone_self]
      rw [map_sub, sub_eq_zero] at h₂
      rw [← h₂, h₁]
    refine ⟨y + H l, Submodule.add_mem _ (supp_mono_set Set.subset_union_left hyY)
      (supp_mono_set Set.subset_union_right (hh.supp_apply hlL)), ?_⟩
    change bd R (y + H l) = Φ (bd R x)
    rw [hΦ, hdrop, map_add, map_add, bd_bd, zero_add, hh.bd_apply hlL]
    abel
  let F₁ : RedHom R (Y ∪ C) d →ₗ[R] RedHom R (Y ∪ K) d := redHomLift Φ hΦ₁ hΦ₂
  let F₂ : RedHom R K d →ₗ[R] RedHom R (Y ∪ K) d := redHomLift LinearMap.id
    (fun z hz => ⟨supp_mono_set Set.subset_union_right hz.1, hz.2⟩) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, supp_mono_set Set.subset_union_right hx, rfl⟩)
  have hsplit {n : ℕ} {c : Finset α →₀ R} (hc : supp R (Y ∪ K) n c) :
      ∃ a b, supp R Y n a ∧ supp R K n b ∧ c = a + b := by
    classical
    refine ⟨c.filter (· ∈ Y), c.filter (· ∉ Y), (supp_iff R).2 fun s hs => ?_,
      (supp_iff R).2 fun s hs => ?_, (Finsupp.filter_add_filter_not c (· ∈ Y)).symm⟩
    · by_cases hq : s ∈ Y
      · rw [Finsupp.filter_apply_pos _ _ hq] at hs
        exact ⟨hq, ((supp_iff R).1 hc s hs).2⟩
      · exact (hs (Finsupp.filter_apply_neg _ _ hq)).elim
    · by_cases hq : s ∈ Y
      · exact (hs (Finsupp.filter_apply_neg (· ∉ Y) _ (not_not.2 hq))).elim
      · rw [Finsupp.filter_apply_pos (· ∉ Y) _ hq] at hs
        exact ⟨((supp_iff R).1 hc s hs).1.resolve_left hq, ((supp_iff R).1 hc s hs).2⟩
  refine ⟨(LinearEquiv.ofBijective (F₁.coprod F₂) ⟨?_, fun x => ?_⟩).symm⟩
  · refine (injective_iff_map_eq_zero _).2 fun ⟨x, a⟩ hxa => ?_
    obtain ⟨⟨z, hz⟩, rfl⟩ := homClass_surjective d x
    obtain ⟨⟨a, ha⟩, rfl⟩ := homClass_surjective d a
    have hxa' : homClass R (Y ∪ K) d (⟨Φ z, hΦ₁ z hz⟩ +
        ⟨a, supp_mono_set Set.subset_union_right ha.1, ha.2⟩) = 0 := by
      rw [map_add]
      exact hxa
    replace hxa := homClass_eq_zero_iff.1 hxa'
    obtain ⟨x, hx, hbx⟩ := hxa
    change bd R x = Φ z + a at hbx
    obtain ⟨xY, xK, hxY, hxK, rfl⟩ := hsplit hx
    set y := dropVertex R q z with hy
    have hyY : supp R Y (d + 1) y := hdropY hz.1
    have hzy : z = y - cone R q (bd R y) := by
      have h₁ : cone R q (bd R (z - y)) = z - y := cone_bd_of_forall_mem mem_of_sub_dropVertex
      rw [map_sub, show bd R z = 0 from hz.2, zero_sub, map_neg] at h₁
      rw [sub_eq_add_neg, h₁]
      abel
    -- the common value lies in `L`
    set u := y - bd R xY with hu
    have hu' : u = bd R xK + H (bd R y) - a := by
      rw [map_add, hΦ] at hbx
      rw [hu, eq_sub_iff_add_eq, sub_add_eq_add_sub, sub_eq_iff_eq_add]
      have : y + a = (bd R xY + bd R xK) + H (bd R y) := by
        rw [hbx]
        abel
      rw [this]
      abel
    have huL : supp R L (d + 1) u := by
      rw [← hYK]
      refine supp_inter (Submodule.sub_mem _ hyY (supp_bd R hY hxY)) ?_
      rw [hu']
      exact Submodule.sub_mem _
        (Submodule.add_mem _ (supp_bd R hK hxK) (hh.supp_apply (hbdL hz))) ha.1
    have hbu : bd R u = bd R y := by rw [hu, map_sub, bd_bd, sub_zero]
    refine Prod.ext ?_ ?_
    · refine homClass_eq_zero_iff.2 ⟨xY + cone R q u, Submodule.add_mem _
        (supp_mono_set Set.subset_union_left hxY) ((supp_iff R).2 fun s hs => ?_), ?_⟩
      · obtain ⟨t, ht, hqt, rfl⟩ := exists_of_cone_apply_ne_zero R hs
        obtain ⟨htL, htn⟩ := (supp_iff R).1 huL t ht
        refine ⟨Or.inr ((hC _).2 (by rwa [Finset.erase_insert hqt])), ?_⟩
        rw [Finset.card_insert_of_notMem hqt, htn]
      · change bd R (xY + cone R q u) = z
        rw [map_add, bd_cone_eq, hbu, hzy, hu]
        abel
    · refine homClass_eq_zero_iff.2 ⟨xK - H u, Submodule.sub_mem _ hxK (hh.supp_apply huL), ?_⟩
      change bd R (xK - H u) = a
      rw [map_sub, hh.bd_apply huL, hbu]
      change bd R xK - (u - H (bd R y)) = a
      rw [hu']
      abel
  · obtain ⟨⟨z, hz⟩, rfl⟩ := homClass_surjective d x
    obtain ⟨y, k, hy, hk, rfl⟩ := hsplit hz.1
    have hbz : bd R y + bd R k = 0 := by
      rw [← map_add]
      exact hz.2
    have hbL : supp R L d (bd R y) := by
      rw [← hYK]
      refine supp_inter (supp_bd R hY hy) ?_
      rw [eq_neg_of_add_eq_zero_left hbz]
      exact Submodule.neg_mem _ (supp_bd R hK hk)
    -- the cycle `y - q * ∂y`
    have hw : y - cone R q (bd R y) ∈ cycles R (Y ∪ C) d := by
      refine ⟨Submodule.sub_mem _ (supp_mono_set Set.subset_union_left hy)
        ((supp_iff R).2 fun s hs => ?_), ?_⟩
      · obtain ⟨t, ht, hqt, rfl⟩ := exists_of_cone_apply_ne_zero R hs
        obtain ⟨htL, htn⟩ := (supp_iff R).1 hbL t ht
        refine ⟨Or.inr ((hC _).2 (by rwa [Finset.erase_insert hqt])), ?_⟩
        rw [Finset.card_insert_of_notMem hqt, htn]
      · change bd R (y - cone R q (bd R y)) = 0
        rw [map_sub, bd_cone_eq, bd_bd, map_zero, sub_zero, sub_self]
    have hdrop : dropVertex R q (y - cone R q (bd R y)) = y := by
      refine Finsupp.ext fun s => ?_
      rw [dropVertex_apply]
      split_ifs with hq
      · by_contra hs
        exact hqY s ((supp_iff R).1 hy s (Ne.symm hs)).1 hq
      · rw [Finsupp.sub_apply, sub_eq_self]
        by_contra hs
        obtain ⟨t, -, -, rfl⟩ := exists_of_cone_apply_ne_zero R hs
        exact hq (Finset.mem_insert_self q t)
    have hk' : k + H (bd R y) ∈ cycles R K d := by
      refine ⟨Submodule.add_mem _ hk (hh.supp_apply hbL), ?_⟩
      change bd R (k + H (bd R y)) = 0
      rw [map_add, hh.bd_apply hbL, bd_bd, map_zero, sub_zero, add_comm]
      exact hbz
    refine ⟨(homClass R _ d ⟨_, hw⟩, homClass R _ d ⟨_, hk'⟩), ?_⟩
    change homClass R (Y ∪ K) d ⟨Φ _, hΦ₁ _ hw⟩ + homClass R (Y ∪ K) d ⟨k + H (bd R y),
      supp_mono_set Set.subset_union_right hk'.1, hk'.2⟩ = _
    rw [← map_add]
    refine congrArg _ (Subtype.ext ?_)
    change Φ (y - cone R q (bd R y)) + (k + H (bd R y)) = y + k
    rw [hΦ, hdrop]
    abel

end Swap

/-! ### Joins with a simplex -/

/-- **Null-homotopies and joins.** Let `h` be a null-homotopy of the inclusion of the chains of `L`
into those of `K`, and let `r` be a finite set of further vertices. There is a null-homotopy `h'`
for the joins of `L` and `K` with the simplex on `r`, such that all faces in the chain `h' s` have
the same vertices in `r` as `s`. -/
theorem IsChainNull.exists_join {L K : Set (Finset α)} {h : Finset α → Finset α →₀ R}
    (hh : IsChainNull R L K h) (r : Finset α) (hL : ∀ s ∈ L, Disjoint s r)
    (hK : ∀ s ∈ K, Disjoint s r) :
    ∃ h' : Finset α → Finset α →₀ R, ∀ s, s \ r ∈ L →
      (∀ u, h' s u ≠ 0 → u \ r ∈ K ∧ u ∩ r = s ∩ r ∧ u.card = s.card + 1) ∧
        bd R (h' s) = single s 1 - linearCombination R h' (bdFace R s) := by
  classical
  induction r using Finset.induction_on with
  | empty =>
    refine ⟨h, fun s hs => ?_⟩
    rw [Finset.sdiff_empty] at hs
    refine ⟨fun u hu => ?_, (hh s hs).2⟩
    obtain ⟨h₁, h₂⟩ := (supp_iff R).1 (hh s hs).1 u hu
    exact ⟨by rwa [Finset.sdiff_empty], by simp, h₂⟩
  | insert v r hvr ih =>
  obtain ⟨g, hg⟩ := ih (fun s hs => (hL s hs).mono_right (Finset.subset_insert v r))
    fun s hs => (hK s hs).mono_right (Finset.subset_insert v r)
  have hKv : ∀ s ∈ K, v ∉ s := fun s hs hv =>
    Finset.disjoint_left.1 (hK s hs) hv (Finset.mem_insert_self v r)
  let g' : Finset α → Finset α →₀ R := fun s =>
    if v ∈ s then -sgn R s v • cone R v (g (s.erase v)) else g s
  have hg'₀ {s : Finset α} (hs : v ∉ s) : g' s = g s := ite_eq_right hs
  have hg'₁ {t : Finset α} (ht : v ∉ t) :
      linearCombination R g' (coneFace R v t) = -cone R v (g t) := by
    have hins : g' (insert v t) = -sgn R (insert v t) v • cone R v (g t) := by
      change (if v ∈ insert v t then _ else _) = _
      rw [ite_eq_left (Finset.mem_insert_self v t), Finset.erase_insert ht]
    rw [coneFace_of_notMem R ht, map_smul, linearCombination_single, one_smul, hins, smul_smul,
      mul_neg, sgn_sq, neg_one_smul]
  -- the formula for the faces that contain `v`
  have hbdFace {t : Finset α} (ht : v ∉ t) :
      linearCombination R g' (bdFace R t) = linearCombination R g (bdFace R t) ∧
        linearCombination R g' (cone R v (bdFace R t)) =
          -cone R v (linearCombination R g (bdFace R t)) := by
    rw [bdFace]
    simp only [map_sum, map_smul, linearCombination_single, cone_single, one_smul]
    refine ⟨Finset.sum_congr rfl fun w _ => ?_, ?_⟩
    · rw [hg'₀ fun h => ht (Finset.mem_of_mem_erase h)]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hg'₁ fun h => ht (Finset.mem_of_mem_erase h), smul_neg]
  refine ⟨g', fun s hs => ?_⟩
  by_cases hv : v ∈ s
  · set t := s.erase v with ht
    have hvt : v ∉ t := Finset.notMem_erase v s
    have hst : s = insert v t := (Finset.insert_erase hv).symm
    have htL : t \ r ∈ L := by
      rw [hst, Finset.insert_sdiff_insert] at hs
      rwa [Finset.sdiff_insert_of_notMem hvt] at hs
    obtain ⟨h₁, h₂⟩ := hg t htL
    constructor
    · intro u hu
      have hg's : g' s = -sgn R s v • cone R v (g t) := ite_eq_left hv
      rw [hg's, Finsupp.smul_apply] at hu
      obtain ⟨w, hw, hvw, rfl⟩ := exists_of_cone_apply_ne_zero R (right_ne_zero_of_smul hu)
      obtain ⟨hw₁, hw₂, hw₃⟩ := h₁ w hw
      refine ⟨?_, ?_, ?_⟩
      · rwa [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hvw]
      · rw [hst, ← Finset.insert_inter_distrib, ← Finset.insert_inter_distrib, hw₂]
      · rw [Finset.card_insert_of_notMem hvw, hst, Finset.card_insert_of_notMem hvt, hw₃]
    · have hsing : single s (1 : R) = sgn R s v • coneFace R v t := by
        rw [coneFace_of_notMem R hvt, ← hst, smul_smul, sgn_sq, one_smul]
      have h₃ : g' s = sgn R s v • linearCombination R g' (coneFace R v t) := by
        rw [← map_smul, ← hsing, linearCombination_single, one_smul]
      have h₄ : bdFace R s = sgn R s v • bd R (coneFace R v t) := by
        rw [← map_smul, ← hsing, bd_single_one]
      rw [h₃, h₄, hsing, map_smul, map_smul, ← smul_sub, hg'₁ hvt, bd_coneFace R hvt, map_neg,
        bd_cone_eq, h₂, map_sub, map_sub, linearCombination_single, one_smul, hg'₀ hvt,
        bd_single_one, (hbdFace hvt).2, cone_single, one_smul]
      congr 1
      abel
  · have hs' : s \ r ∈ L := by rwa [Finset.sdiff_insert_of_notMem hv] at hs
    obtain ⟨h₁, h₂⟩ := hg s hs'
    rw [hg'₀ hv, (hbdFace hv).1]
    refine ⟨fun u hu => ?_, h₂⟩
    obtain ⟨hu₁, hu₂, hu₃⟩ := h₁ u hu
    have hvu : v ∉ u := fun hvu => hKv _ hu₁ (Finset.mem_sdiff.2 ⟨hvu, hvr⟩)
    refine ⟨by rwa [Finset.sdiff_insert_of_notMem hvu], ?_, hu₃⟩
    rw [Finset.inter_insert_of_notMem hvu, Finset.inter_insert_of_notMem hv, hu₂]

/-- **Exchanging a join for a cone.** Let `Y`, `K` and `L` be families of finite sets that are
closed under subsets with `Y ∩ K = L`, and let `C` be the cone over `L` with an apex `q` that is not
a vertex of `Y`. Let `r` be a finite set, `L₀` and `K₀` families of finite sets that are disjoint
from `r`, such that `K` contains the join of `K₀` with all sets `s ∩ r` for `s ∈ L`, and
`s \ r ∈ L₀` for `s ∈ L`. If the sets in `L₀` have at most `n` elements and the reduced homology of
`K₀` vanishes in the degrees below `n`, then `H̃_d(Y ∪ K) ≅ H̃_d(Y ∪ C) × H̃_d(K)`. -/
theorem nonempty_redHom_equiv_swap_join {Y K C L L₀ K₀ : Set (Finset α)} {q : α} {r : Finset α}
    {n d : ℕ} (hY : ∀ s ∈ Y, ∀ t ⊆ s, t ∈ Y) (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K)
    (hYK : Y ∩ K = L)
    (hC : ∀ s t : Finset α, (∀ x, x ∈ t ↔ x ∈ s ∧ x ≠ q) → (s ∈ C ↔ t ∈ L)) (hqY : ∀ s ∈ Y, q ∉ s)
    (hK₀ : ∀ s ∈ K₀, ∀ t ⊆ s, t ∈ K₀) (hLK₀ : L₀ ⊆ K₀) (hr : ∀ s ∈ K₀, ∀ x ∈ s, x ∉ r)
    (hn : ∀ s ∈ L₀, s.card ≤ n) (hacy : ∀ j < n + 1, Acyc R K₀ j)
    (hLL₀ : ∀ s ∈ L, ∀ t : Finset α, (∀ x, x ∈ t ↔ x ∈ s ∧ x ∉ r) → t ∈ L₀)
    (hKK₀ : ∀ s ∈ L, ∀ t ∈ K₀, ∀ u : Finset α, (∀ x, x ∈ u ↔ x ∈ t ∨ x ∈ s ∧ x ∈ r) → u ∈ K) :
    Nonempty (RedHom R (Y ∪ K) d ≃ₗ[R] RedHom R (Y ∪ C) d × RedHom R K d) := by
  obtain ⟨h, h₁, h₂, -⟩ := exists_contraction (R := R) hK₀ hacy
  have hnull : IsChainNull R L₀ K₀ h := fun s hs =>
    ⟨h₁ s (hLK₀ hs) (Nat.lt_succ_of_le (hn s hs)), h₂ s (hLK₀ hs) (Nat.lt_succ_of_le (hn s hs))⟩
  obtain ⟨h', hh'⟩ := hnull.exists_join r
    (fun s hs => Finset.disjoint_left.2 (hr s (hLK₀ hs)))
    fun s hs => Finset.disjoint_left.2 (hr s hs)
  refine nonempty_redHom_equiv_swap (h := h') hY hK hYK (fun s => hC s _ fun x => ?_) hqY
    fun s hs => ?_
  · rw [Finset.mem_erase, and_comm]
  obtain ⟨h₃, h₄⟩ := hh' s (hLL₀ s hs _ fun x => Finset.mem_sdiff)
  refine ⟨(supp_iff R).2 fun u hu => ?_, h₄⟩
  obtain ⟨h₅, h₆, h₇⟩ := h₃ u hu
  refine ⟨hKK₀ s hs _ h₅ u fun x => ?_, h₇⟩
  rw [← Finset.mem_inter, ← h₆, Finset.mem_sdiff, Finset.mem_inter]
  tauto

end TopComb.SetChain
