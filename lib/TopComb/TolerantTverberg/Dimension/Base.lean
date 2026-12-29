module

public import TopComb.TolerantTverberg.Dimension.BaseCone
public import TopComb.PLApprox.Generic

/-!
# The base map: a cone map in general position

* `IsGenericVertices r g`: for pairwise disjoint sets `τ i` with at most `(r - 1) (e + 1)` vertices
  in total, the equations `∑_{v ∈ τ i} c i v (g v, 1) = P` for all `i` have only the trivial
  solution. Such `g` exist by `TopComb.PLApprox.dense_gen`.
* `IsGenericApices r s g α`: a condition on the apices `(α A, 1)`. For given `g` it excludes
  finitely many proper affine subspaces (`eventually_forall_ne`), so all apices can be taken at
  height `1`.
* `isConeData_of_isGeneric`: under these conditions the cone map is in general position.
* `baseMapStmt`: the statement `BaseMapStmt` for `d = r k`, `r ≥ 2`, `k ≥ 3`.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace TopComb.TolerantTverberg.Dimension

variable {r N e s : ℕ} {g : Fin (N + 1) → Fin e → ℝ}

/-! ### Generic vertices -/

/-- The vertices `g v ∈ ℝ^e` are generic for `r`-tuples of pairwise disjoint sets with at most
`(r - 1) (e + 1)` elements in total: linear combinations of the points `(g v, 1)`, `v ∈ τ i`, that
are equal for all `i` are trivial. -/
def IsGenericVertices (r : ℕ) (g : Fin (N + 1) → Fin e → ℝ) : Prop :=
  ∀ τ : Fin r → Finset (Fin (N + 1)), (Pairwise fun i j => Disjoint (τ i) (τ j)) →
    (∀ i, #(τ i) ≤ e + 1) → ∑ i, #(τ i) ≤ (r - 1) * (e + 1) →
    ∀ (c : Fin r → Fin (N + 1) → ℝ) (p : Fin e → ℝ) (S : ℝ),
      (∀ i, ∑ v ∈ τ i, c i v • g v = p) → (∀ i, ∑ v ∈ τ i, c i v = S) → ∀ i, ∀ v ∈ τ i, c i v = 0

theorem exists_isGenericVertices (hr : 1 ≤ r) (N e : ℕ) :
    ∃ g : Fin (N + 1) → Fin e → ℝ, IsGenericVertices r g := by
  obtain ⟨Y, hY⟩ := (PLApprox.dense_gen (N := 1) (d := e) hr N).nonempty
  let ι : Fin (N + 1) ↪ (Fin 1 → ℤ) := ⟨fun v _ => ((v : ℕ) : ℤ), fun v w h => by
    have : ((v : ℕ) : ℤ) = ((w : ℕ) : ℤ) := congrFun h 0
    exact Fin.ext (by exact_mod_cast this)⟩
  refine ⟨fun v => Y (ι v), fun τ hd hc hsum c p S hp hS i v hv => ?_⟩
  have hD : PLApprox.InjD Y fun i => (τ i).map ι := by
    refine hY _ ⟨fun i b hb => ?_, fun i j hij => (disjoint_map ι).2 (hd hij), fun i => ?_, ?_⟩
    · obtain ⟨v, -, rfl⟩ := mem_map.1 hb
      refine PLApprox.mem_Lat.2 ⟨fun _ _ _ => le_rfl, fun _ => ⟨Int.natCast_nonneg _, ?_⟩⟩
      change ((v : ℕ) : ℤ) ≤ N
      exact_mod_cast Nat.lt_succ_iff.1 v.isLt
    · rw [card_map]; exact hc i
    · simpa only [card_map] using hsum
  have h1 := hD.eq_zero (fun i => Function.extend ι (c i) 0)
    (fun k => if h : (k : ℕ) < e then p ⟨k, h⟩ else S) (fun i => ?_) i (ι v) (mem_map_of_mem _ hv)
  · rwa [ι.injective.extend_apply] at h1
  · rw [sum_map]
    simp only [ι.injective.extend_apply]
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PLApprox.hatY]
    split_ifs with hk
    · simpa using congrFun (hp i) ⟨k, hk⟩
    · simpa using hS i

theorem IsGenericVertices.affineIndependent (hg : IsGenericVertices r g) (hr : 2 ≤ r)
    {A : Finset (Fin (N + 1))} (hA : #A ≤ e + 1) : AffineIndependent ℝ fun v : A => g v := by
  classical
  rw [affineIndependent_iff]
  intro t w hw0 hw v hv
  let i₀ : Fin r := ⟨0, by omega⟩
  let c : Fin (N + 1) → ℝ := fun v => if h : v ∈ A then w ⟨v, h⟩ else 0
  have hc : ∀ v : A, c v = w v := fun v => by simp [c]
  have h1 := hg (fun i => if i = i₀ then t.map (Function.Embedding.subtype _) else ∅)
    (fun i j hij => ?_) (fun i => ?_) ?_ (fun _ => c) 0 0 (fun i => ?_) (fun i => ?_) i₀ v
    (by simpa using hv)
  · rwa [hc] at h1
  · by_cases hi : i = i₀
    · have : j ≠ i₀ := fun h => hij (hi.trans h.symm)
      simp [this]
    · simp [hi]
  · have : #t ≤ e + 1 := by
      have := card_le_univ t
      rw [Fintype.card_coe] at this
      exact this.trans hA
    by_cases hi : i = i₀ <;> simp [hi, this]
  · rw [Fintype.sum_eq_single i₀ fun i hi => by simp [hi]]
    have := card_le_univ t
    rw [Fintype.card_coe] at this
    simp only [ite_true, card_map]
    calc #t ≤ 1 * (e + 1) := by omega
      _ ≤ (r - 1) * (e + 1) := Nat.mul_le_mul_right _ (by omega)
  · by_cases hi : i = i₀
    · simpa [hi, hc] using hw
    · simp [hi]
  · by_cases hi : i = i₀
    · simpa [hi, hc] using hw0
    · simp [hi]

theorem isPLOn_affMap (K : Cx N) : IsPLOn K (affMap g) := by
  let L : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin e → ℝ) :=
    ∑ v, (LinearMap.proj v : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ).smulRight (g v)
  have hL : affMap g = L.toAffineMap := by
    funext x
    simp [affMap, L]
  rw [hL]
  exact isPLOn_of_isPiecewiseAffineOn (isPiecewiseAffineOn_affineMap _ _)

/-- The affine map on `L` with generic vertices is in general position: it has no global `r`-fold
points. -/
theorem IsGenericVertices.isGP (hg : IsGenericVertices r g) (hrs : r * s = (r - 1) * (e + 1))
    (hse : s ≤ e) (hr : 1 ≤ r) : IsGP (skelCard N s) (ddH r s) (affMap g) := by
  have h0 : ∀ σ, IsPiCell (skelCard N s) (ddH r s) σ → interPts (affMap g) σ = ∅ := by
    rintro σ ⟨hK, hd, -⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    let i₀ : Fin r := ⟨0, hr⟩
    have h1 := hg σ (fun i j hij => hd i j hij) (fun i => (hK i).2.trans (by omega))
      (by
        rw [← hrs]
        exact (sum_le_card_nsmul _ _ s fun i _ => (hK i).2).trans (by simp))
      x (affMap g (x i₀)) 1 (fun i => ?_) (fun i => ?_) i₀
    · have h2 := (hx.1 i₀).1.2
      rw [← sum_subset (subset_univ (σ i₀)) fun v _ hv => eq_zero_of_mem_face (hx.1 i₀) hv,
        sum_eq_zero h1] at h2
      exact zero_ne_one h2
    · rw [← hx.2 i i₀, affMap]
      exact sum_subset (subset_univ _) fun v _ hv => by
        rw [eq_zero_of_mem_face (hx.1 i) hv, zero_smul]
    · rw [← (hx.1 i).1.2]
      exact sum_subset (subset_univ _) fun v _ hv => eq_zero_of_mem_face (hx.1 i) hv
  refine ⟨isPLOn_affMap _, (continuous_affMap g).continuousOn, fun σ hσ _ => h0 σ hσ,
    fun σ hσ => ?_⟩
  rw [h0 σ hσ.1]
  exact ⟨Set.finite_empty, fun x hx => absurd hx (Set.notMem_empty x)⟩

/-! ### Generic apices -/

/-- Let `g` be generic and let `A₁, …, A_r` be distinct. For generic points `α (A i) ∈ ℝ^e` all
solutions `y` of the equations `∑_{v ∈ τ i} y i v g v + α (A i) = p`, `∑_{v ∈ τ i} y i v = S` (with
`p`, `S` independent of `i`) satisfy `ℓ y ≠ c`, provided some `y₀` with equal sums does. -/
theorem IsGenericVertices.eventually_forall_ne (hg : IsGenericVertices r g)
    {τ : Fin r → Finset (Fin (N + 1))} (hd : Pairwise fun i j => Disjoint (τ i) (τ j))
    (hc : ∀ i, #(τ i) ≤ e + 1) (hsum : ∑ i, #(τ i) ≤ (r - 1) * (e + 1))
    {A : Fin r → Finset (Fin (N + 1))} (hA : Function.Injective A)
    (ℓ : (Fin r → Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hℓ : ∀ y : Fin r → Fin (N + 1) → ℝ, (∀ i, ∀ v ∈ τ i, y i v = 0) → ℓ y = 0)
    {y₀ : Fin r → Fin (N + 1) → ℝ} {S₀ : ℝ} (hy₀ : ∀ i, ∑ v ∈ τ i, y₀ i v = S₀) (h₀ : ℓ y₀ ≠ c) :
    ∀ᶠ α in genericFilter (Finset (Fin (N + 1)) → Fin e → ℝ),
      ∀ (y : Fin r → Fin (N + 1) → ℝ) (p : Fin e → ℝ) (S : ℝ),
        (∀ i, ∑ v ∈ τ i, y i v • g v + α (A i) = p) → (∀ i, ∑ v ∈ τ i, y i v = S) → ℓ y ≠ c := by
  classical
  let Q : AffineSubspace ℝ (Finset (Fin (N + 1)) → Fin e → ℝ) :=
    { carrier := {α | ∃ (y : Fin r → Fin (N + 1) → ℝ) (p : Fin e → ℝ) (S : ℝ),
        (∀ i, ∑ v ∈ τ i, y i v • g v + α (A i) = p) ∧ (∀ i, ∑ v ∈ τ i, y i v = S) ∧ ℓ y = c}
      smul_vsub_vadd_mem' := by
        rintro t α₁ α₂ α₃ ⟨y₁, p₁, S₁, h₁, h₁', h₁''⟩ ⟨y₂, p₂, S₂, h₂, h₂', h₂''⟩
          ⟨y₃, p₃, S₃, h₃, h₃', h₃''⟩
        refine ⟨t • (y₁ - y₂) + y₃, t • (p₁ - p₂) + p₃, t * (S₁ - S₂) + S₃, fun i => ?_,
          fun i => ?_, ?_⟩
        · rw [← h₁ i, ← h₂ i, ← h₃ i]
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_smul, sub_smul,
            mul_smul, sum_add_distrib, ← smul_sum, sum_sub_distrib, vsub_eq_sub, vadd_eq_add,
            smul_sub, smul_add]
          abel
        · rw [← h₁' i, ← h₂' i, ← h₃' i]
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib,
            ← mul_sum, sum_sub_distrib]
        · rw [map_add, map_smul, map_sub, h₁'', h₂'', h₃'', sub_self, smul_zero, zero_add] }
  have hQ : ∀ α, α ∈ Q ↔ ∃ (y : Fin r → Fin (N + 1) → ℝ) (p : Fin e → ℝ) (S : ℝ),
      (∀ i, ∑ v ∈ τ i, y i v • g v + α (A i) = p) ∧ (∀ i, ∑ v ∈ τ i, y i v = S) ∧ ℓ y = c :=
    fun α => Iff.rfl
  by_cases hne : (Q : Set (Finset (Fin (N + 1)) → Fin e → ℝ)).Nonempty
  · refine (eventually_genericFilter_not_mem Q fun htop => ?_).mono fun α hα y p S h h' h'' =>
      hα ((hQ α).2 ⟨y, p, S, h, h', h''⟩)
    -- the point with the solution `y₀`
    let α : Finset (Fin (N + 1)) → Fin e → ℝ :=
      Function.extend A (fun i => - ∑ v ∈ τ i, y₀ i v • g v) 0
    have hα : α ∈ Q := by
      rw [(AffineSubspace.direction_eq_top_iff_of_nonempty hne).1 htop]
      exact AffineSubspace.mem_top _ _ _
    obtain ⟨y, p, S, h, h', h''⟩ := (hQ α).1 hα
    have h1 := hg τ hd hc hsum (y - y₀) p (S - S₀) (fun i => ?_) fun i => ?_
    · have h2 := hℓ _ h1
      rw [map_sub, sub_eq_zero, h''] at h2
      exact h₀ h2.symm
    · rw [← h i]
      simp only [α, hA.extend_apply, Pi.sub_apply, sub_smul, sum_sub_distrib]
      exact sub_eq_add_neg _ _
    · simp only [Pi.sub_apply, sum_sub_distrib, h' i, hy₀ i]
  · exact Filter.Eventually.of_forall fun α y p S h h' h'' => hne ⟨α, (hQ α).2
      ⟨y, p, S, h, h', h''⟩⟩

/-- The apices `(α A, 1)` are generic for the vertices `g`: for a balanced tuple `A` and vertices
`w i ∈ A i`, solutions `y` of `∑_{v ∈ A i ∖ {w i}} y i v g v + α (A i) = p` and
`∑_{v ∈ A i ∖ {w i}} y i v = S` have `S ≠ -1` and no coefficient `0`. -/
def IsGenericApices (r s : ℕ) (g : Fin (N + 1) → Fin e → ℝ)
    (α : Finset (Fin (N + 1)) → Fin e → ℝ) : Prop :=
  ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A → ∀ w : Fin r → Fin (N + 1),
    (∀ i, w i ∈ A i) → ∀ (y : Fin r → Fin (N + 1) → ℝ) (p : Fin e → ℝ) (S : ℝ),
      (∀ i, ∑ v ∈ (A i).erase (w i), y i v • g v + α (A i) = p) →
      (∀ i, ∑ v ∈ (A i).erase (w i), y i v = S) →
        S ≠ -1 ∧ ∀ i, ∀ v ∈ (A i).erase (w i), y i v ≠ 0

private theorem IsTuple.injective {m : ℕ} (hm : 1 ≤ m) {A : Fin r → Finset (Fin (N + 1))}
    (hA : IsTuple m A) : Function.Injective A := fun i j hij => by
  by_contra hne
  have h1 := hA.2 hne
  simp only [hij, disjoint_self, bot_eq_empty] at h1
  have := hA.1 j
  rw [h1, card_empty] at this
  omega

theorem IsGenericVertices.exists_isGenericApices (hg : IsGenericVertices r g) (hr : 1 ≤ r)
    (hs : 1 ≤ s) (hse : s ≤ e) (hrs : r * s = (r - 1) * (e + 1)) :
    ∃ α, IsGenericApices r s g α := by
  classical
  suffices h : ∀ᶠ α in genericFilter (Finset (Fin (N + 1)) → Fin e → ℝ),
      IsGenericApices r s g α by
    obtain ⟨α, -, hα⟩ := genericFilter.exists_mem isOpen_univ Set.univ_nonempty h
    exact ⟨α, hα⟩
  unfold IsGenericApices
  rw [Filter.eventually_all]
  intro A
  by_cases hA : IsTuple (s + 1) A
  swap
  · exact Filter.Eventually.of_forall fun _ h => absurd h hA
  have hinj := hA.injective (by omega)
  suffices h : ∀ w : Fin r → Fin (N + 1), ∀ᶠ α in genericFilter (Finset (Fin (N + 1)) → Fin e → ℝ),
      (∀ i, w i ∈ A i) → ∀ (y : Fin r → Fin (N + 1) → ℝ) (p : Fin e → ℝ) (S : ℝ),
        (∀ i, ∑ v ∈ (A i).erase (w i), y i v • g v + α (A i) = p) →
        (∀ i, ∑ v ∈ (A i).erase (w i), y i v = S) →
          S ≠ -1 ∧ ∀ i, ∀ v ∈ (A i).erase (w i), y i v ≠ 0 from
    (Filter.eventually_all.2 h).mono fun α hα _ => hα
  intro w
  by_cases hw : ∀ i, w i ∈ A i
  swap
  · exact Filter.Eventually.of_forall fun _ h => absurd h hw
  have hcard : ∀ i, #((A i).erase (w i)) = s := fun i => by
    rw [card_erase_of_mem (hw i), hA.1 i, Nat.add_sub_cancel]
  have hd : Pairwise fun i j => Disjoint ((A i).erase (w i)) ((A j).erase (w j)) := fun i j hij =>
    (hA.2 hij).mono (erase_subset _ _) (erase_subset _ _)
  have hc : ∀ i, #((A i).erase (w i)) ≤ e + 1 := fun i => by rw [hcard]; omega
  have hsum : ∑ i, #((A i).erase (w i)) ≤ (r - 1) * (e + 1) := by
    rw [← hrs]; simp [hcard]
  let i₀ : Fin r := ⟨0, hr⟩
  -- the condition `S ≠ -1`
  have h1 := hg.eventually_forall_ne hd hc hsum hinj
    (∑ v ∈ (A i₀).erase (w i₀), (LinearMap.proj v : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ).comp
      (LinearMap.proj i₀ : (Fin r → Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ))) (-1)
    (fun y hy => by simpa using sum_eq_zero (hy i₀)) (y₀ := 0) (S₀ := 0) (by simp) (by simp)
  -- the condition `y i v ≠ 0`
  have h2 : ∀ i₁ : Fin r, ∀ v₁ : Fin (N + 1),
      ∀ᶠ α in genericFilter (Finset (Fin (N + 1)) → Fin e → ℝ), v₁ ∈ (A i₁).erase (w i₁) →
        ∀ (y : Fin r → Fin (N + 1) → ℝ) (p : Fin e → ℝ) (S : ℝ),
          (∀ i, ∑ v ∈ (A i).erase (w i), y i v • g v + α (A i) = p) →
          (∀ i, ∑ v ∈ (A i).erase (w i), y i v = S) → y i₁ v₁ ≠ 0 := by
    intro i₁ v₁
    by_cases hv₁ : v₁ ∈ (A i₁).erase (w i₁)
    swap
    · exact Filter.Eventually.of_forall fun _ h => absurd h hv₁
    have hu : ∀ i, ∃ u ∈ (A i).erase (w i), i = i₁ → u = v₁ := fun i => by
      by_cases hi : i = i₁
      · subst hi
        exact ⟨v₁, hv₁, fun _ => rfl⟩
      · obtain ⟨u, hu⟩ := card_pos.1 (by rw [hcard i]; omega : 0 < #((A i).erase (w i)))
        exact ⟨u, hu, fun h => absurd h hi⟩
    choose u hu hu₁ using hu
    refine (hg.eventually_forall_ne hd hc hsum hinj
      ((LinearMap.proj v₁ : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ).comp
        (LinearMap.proj i₁ : (Fin r → Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ))) 0
      (fun y hy => by simpa using hy i₁ v₁ hv₁) (y₀ := fun i v => if v = u i then 1 else 0)
      (S₀ := 1) (fun i => by rw [sum_ite_eq' _ (u i), ite_eq_left (hu i)])
      (by simp [hu₁ i₁ rfl])).mono fun α hα _ y p S h h' => by simpa using hα y p S h h'
  filter_upwards [h1, Filter.eventually_all.2 fun i₁ => Filter.eventually_all.2 (h2 i₁)]
    with α hα1 hα2 _ y p S h h'
  refine ⟨fun hS => hα1 y p S h h' ?_, fun i v hv => hα2 i v hv y p S h h'⟩
  simpa [hS] using h' i₀

/-! ### General position of the cone map -/

section Generic

variable {α : Finset (Fin (N + 1)) → Fin e → ℝ} {A : Fin r → Finset (Fin (N + 1))}
  {w : Fin r → Fin (N + 1)}

/-- The sum of the numbers `x v - x w`, `v ∈ A ∖ {w}`. -/
theorem sum_erase_sub {B : Finset (Fin (N + 1))} (hB : #B = s + 1) {u : Fin (N + 1)} (hu : u ∈ B)
    {x : Fin (N + 1) → ℝ} (hx : ∀ v ∉ B, x v = 0) :
    ∑ v ∈ B.erase u, (x v - x u) = ∑ v, x v - (s + 1) * x u := by
  rw [← sum_subset (subset_univ B) fun v _ hv => hx v hv, ← add_sum_erase _ _ hu, sum_sub_distrib,
    sum_const, card_erase_of_mem hu, hB, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- For apices at height `1`: division of the piece `w` by the height `h = (s + 1) x_w`. -/
theorem sum_div_smul_add {B : Finset (Fin (N + 1))} {u : Fin (N + 1)} (hu : u ∈ B)
    {x : Fin (N + 1) → ℝ} {h : ℝ} (hh : (s + 1) * x u = h) (h0 : h ≠ 0) :
    ∑ v ∈ B.erase u, ((x v - x u) / h) • g v + α B =
      fun k => pieceMap s g (fun B => lift (α B) 1) B u x k.castSucc / h := by
  funext k
  rw [pieceMap_castSucc hu, hh, lift_castSucc, add_div, mul_div_cancel_left₀ _ h0, sum_div]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]

/-- For generic vertices and apices the pieces `w i` of a balanced tuple are transverse. -/
theorem eq_zero_of_pieceMap_eq (hg : IsGenericVertices r g) (hα : IsGenericApices r s g α)
    (hse : s ≤ e) (hrs : r * s = (r - 1) * (e + 1)) (hA : IsTuple (s + 1) A)
    (hw : ∀ i, w i ∈ A i) {u : Fin r → Fin (N + 1) → ℝ} (hu : ∀ i, ∀ v ∉ A i, u i v = 0)
    (hu0 : ∀ i, ∑ v, u i v = 0) {q : Fin (e + 1) → ℝ}
    (hq : ∀ i, pieceMap s g (fun B => lift (α B) 1) (A i) (w i) (u i) = q) : u = 0 := by
  set h := q (Fin.last e) with hh
  have hh' : ∀ i, (s + 1) * u i (w i) = h := fun i => by
    rw [hh, ← hq i, pieceMap_last, lift_last, mul_one]
  have hs0 : ((s : ℝ) + 1) ≠ 0 := by positivity
  by_cases h0 : h = 0
  · have huw : ∀ i, u i (w i) = 0 := fun i => by
      have := hh' i
      rw [h0] at this
      exact (mul_eq_zero.1 this).resolve_left hs0
    have hcard : ∀ i, #((A i).erase (w i)) = s := fun i => by
      rw [card_erase_of_mem (hw i), hA.1 i, Nat.add_sub_cancel]
    have h1 := hg (fun i => (A i).erase (w i))
      (fun i j hij => (hA.2 hij).mono (erase_subset _ _) (erase_subset _ _))
      (fun i => by rw [hcard]; omega) (by rw [← hrs]; simp [hcard]) u (fun k => q k.castSucc) 0
      (fun i => ?_) fun i => ?_
    · funext i v
      by_cases hv : v ∈ (A i).erase (w i)
      · exact h1 i v hv
      · by_cases hvw : v = w i
        · rw [hvw, huw]; rfl
        · exact hu i v fun h => hv (mem_erase.2 ⟨hvw, h⟩)
    · funext k
      rw [← hq i, pieceMap_castSucc (hw i), huw]
      simp
    · have := sum_erase_sub (hA.1 i) (hw i) (hu i)
      simpa [huw, hu0] using this
  · exact absurd rfl (hα A hA w hw (fun i v => (u i v - u i (w i)) / h)
      (fun k => q k.castSucc / h) (-1) (fun i => by
        rw [sum_div_smul_add (hw i) (hh' i) h0, hq i]) fun i => by
          rw [← sum_div, sum_erase_sub (hA.1 i) (hw i) (hu i), hu0, hh', zero_sub, neg_div,
            div_self h0]).1

/-- For generic vertices and apices the coincidences on balanced tuples lie in the interior of cone
pieces. -/
theorem lt_of_mem_interPts (hα : IsGenericApices r s g α) (hA : IsTuple (s + 1) A)
    {x : Fin r → Fin (N + 1) → ℝ} (hxo : ∀ i, x i ∈ openFace (A i))
    (hx : x ∈ interPts (coneMap s g fun B => lift (α B) 1) A)
    (hw : ∀ i, w i ∈ A i ∧ ∀ v ∈ A i, x i (w i) ≤ x i v) (i : Fin r) (v : Fin (N + 1))
    (hv : v ∈ A i) (hvw : v ≠ w i) : x i (w i) < x i v := by
  have hq : ∀ j, pieceMap s g (fun B => lift (α B) 1) (A j) (w j) (x j) =
      coneMap s g (fun B => lift (α B) 1) (x i) := fun j => by
    rw [← coneMap_eq_pieceMap (hA.1 j) (hx.1 j) (hw j).1 (hw j).2]
    exact hx.2 j i
  set q := coneMap s g (fun B => lift (α B) 1) (x i) with hqdef
  set h := q (Fin.last e) with hh
  have hh' : ∀ i, (s + 1) * x i (w i) = h := fun i => by
    rw [hh, ← hq i, pieceMap_last, lift_last, mul_one]
  have h0 : h ≠ 0 := by
    have := pos_of_mem_openFace (hxo i) (hw i).1
    rw [← hh' i]
    positivity
  have h1 := (hα A hA w (fun i => (hw i).1) (fun i v => (x i v - x i (w i)) / h)
    (fun k => q k.castSucc / h) ((1 - h) / h) (fun j => by
      rw [sum_div_smul_add (hw j).1 (hh' j) h0, hq j]) fun j => by
        rw [← sum_div, sum_erase_sub (hA.1 j) (hw j).1 fun v hv => eq_zero_of_mem_face (hx.1 j) hv,
          (hx.1 j).1.2, hh']).2 i v (mem_erase.2 ⟨hvw, hv⟩)
  refine lt_of_le_of_ne ((hw i).2 v hv) fun h2 => h1 ?_
  rw [h2, sub_self, zero_div]

/-- For generic vertices `g` and generic apices `(α A, 1)` the cone map is in general position. -/
theorem isConeData_of_isGeneric (hr : 2 ≤ r) (hs : 1 ≤ s) (hse : s ≤ e)
    (hrs : r * s = (r - 1) * (e + 1)) (hg : IsGenericVertices r g)
    (hα : IsGenericApices r s g α) : IsConeData r s g fun B => lift (α B) 1 := by
  have hpos : ∀ B : Finset (Fin (N + 1)), #B = s + 1 → 0 < lift (α B) 1 (Fin.last e) :=
    fun B _ => by rw [lift_last]; exact one_pos
  have hGP := hg.isGP hrs hse (by omega)
  have hH := isHalfSpaceMap_coneMap_of_isGP (a := fun B => lift (α B) 1) (by omega) hs hrs hpos hGP
  -- the pieces of a coincidence
  have hW : ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A →
      ∀ x ∈ interPts (coneMap s g fun B => lift (α B) 1) A, ∃ w : Fin r → Fin (N + 1),
        ∀ i, w i ∈ A i ∧ ∀ v ∈ A i, v ≠ w i → x i (w i) < x i v := by
    intro A hA x hx
    have h1 : ∀ i, ∃ w ∈ A i, ∀ v ∈ A i, x i w ≤ x i v := fun i =>
      exists_min_image _ _ (card_pos.1 (by rw [hA.1 i]; omega))
    choose w hw hwm using h1
    exact ⟨w, fun i => ⟨hw i, lt_of_mem_interPts hα hA (mem_openFace_of_mem_interPts hH hA hx) hx
      (fun i => ⟨hw i, hwm i⟩) i⟩⟩
  have hpiece : ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A →
      ∀ x ∈ interPts (coneMap s g fun B => lift (α B) 1) A, ∀ w : Fin r → Fin (N + 1),
        (∀ i, w i ∈ A i ∧ ∀ v ∈ A i, v ≠ w i → x i (w i) < x i v) → ∀ i,
          pieceMap s g (fun B => lift (α B) 1) (A i) (w i) (x i) =
            coneMap s g (fun B => lift (α B) 1) (x i) := by
    intro A hA x hx w hw i
    refine (coneMap_eq_pieceMap (hA.1 i) (hx.1 i) (hw i).1 fun v hv => ?_).symm
    by_cases h : v = w i
    · rw [h]
    · exact ((hw i).2 v hv h).le
  refine ⟨hpos, fun B hB => hg.affineIndependent hr (by omega), hGP, continuousOn_coneMap,
    fun σ hσ hlt => ?_, fun σ hσ => ?_, fun σ hσ x hx => ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have h1 := hH.lt_card hσ.1 (fun i j hij => hσ.2.1 i j hij) ⟨x, hx⟩
    have h2 : IsTuple (s + 1) σ :=
      ⟨fun i => le_antisymm (hσ.1 i).2 (h1 i), fun i j hij => hσ.2.1 i j hij⟩
    rw [prodDim_of_isTuple h2, hrs] at hlt
    exact lt_irrefl _ hlt
  · have hA := isTuple_of_isCell hrs hσ
    choose! W hW using hW σ hA
    refine Set.Finite.of_finite_image (Set.toFinite (W '' _)) fun x hx y hy hxy => ?_
    have h1 := eq_zero_of_pieceMap_eq hg hα hse hrs hA (fun i => (hW x hx i).1)
      (u := fun i => x i - y i) (fun i v hv => by
        rw [Pi.sub_apply, eq_zero_of_mem_face (hx.1 i) hv, eq_zero_of_mem_face (hy.1 i) hv,
          sub_zero])
      (fun i => by
        simp only [Pi.sub_apply, sum_sub_distrib, (hx.1 i).1.2, (hy.1 i).1.2, sub_self])
      (q := coneMap s g (fun B => lift (α B) 1) (x ⟨0, by omega⟩) -
        coneMap s g (fun B => lift (α B) 1) (y ⟨0, by omega⟩)) fun i => by
          rw [map_sub, hpiece σ hA x hx _ (hW x hx) i, hx.2 i ⟨0, by omega⟩, show W x i = W y i from
            congrFun hxy i, hpiece σ hA y hy _ (hW y hy) i, hy.2 i ⟨0, by omega⟩]
    exact funext fun i => sub_eq_zero.1 (congrFun h1 i)
  · have hA := isTuple_of_isCell hrs hσ
    obtain ⟨w, hw⟩ := hW σ hA x hx
    have hxo := mem_openFace_of_mem_interPts hH hA hx
    refine ⟨fun i => ⟨hxo i, isAffineNear_coneMap (hA.1 i) (hw i).1 (hw i).2⟩, ?_⟩
    refine localSign_ne_zero_of_injective (by omega) ?_ hσ.1.nonempty
      (L := fun i => pieceMap s g (fun B => lift (α B) 1) (σ i) (w i))
      (fun i v hv => lineDeriv_coneMap (hA.1 i) (hxo i) (hw i).1 (hw i).2 hv)
      fun u q hu hu0 hq => eq_zero_of_pieceMap_eq hg hα hse hrs hA (fun i => (hw i).1) hu hu0 hq
    rw [card_colSet, prodDim_of_isTuple hA, hrs, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega)]

end Generic

/-- **The base map**: for every number of vertices there is a cone map in general position. -/
theorem baseMapStmt {k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) (he : r * k = e + 1) :
    BaseMapStmt r ((r - 1) * k) e := by
  intro N
  obtain ⟨g, hg⟩ := exists_isGenericVertices (r := r) (by omega) N e
  have hs : 1 ≤ (r - 1) * k := Nat.mul_pos (by omega) (by omega)
  have hse : (r - 1) * k ≤ e := by
    have : (r - 1) * k + k = r * k := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hrs : r * ((r - 1) * k) = (r - 1) * (e + 1) := by rw [← he]; ring
  obtain ⟨α, hα⟩ := hg.exists_isGenericApices (by omega) hs hse hrs
  exact ⟨g, _, isConeData_of_isGeneric hr hs hse hrs hg hα⟩

end TopComb.TolerantTverberg.Dimension
