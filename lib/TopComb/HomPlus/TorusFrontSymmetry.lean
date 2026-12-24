module

public import TopComb.HomPlus.TorusFrontCircular
public import TopComb.HomPlus.TorusFrontWidth

/-!
# The reflection of torus fronts, and equidistant selections

* `reflectIso`: the reflection of the plane at the line `x = y` gives an isomorphism from the
  complex of all torus fronts with `m` northbound and `n` eastbound edges to the complex of all torus
  fronts with `n` northbound and `m` eastbound edges.
* `nonempty_circularCell_one_iso`: hence `Φ_{m,N,1}` and `Φ_{N-m,N,1}` are isomorphic.
* `dim_eq_zero_of_mul_eq`, `card_frontComplex_of_mul_eq`, `card_circularCell_of_mul_eq`: for `m ≥ 2`
  the complex `Φ_{m,mg,g}` consists of `g` points.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.4.2, pp. 360
  and 362.
-/

@[expose] public section

open Finset

namespace TopComb.TorusFront

variable {m n g : ℕ}

/-! ### The reflection -/

section Reflect

variable [NeZero (m + n)] [NeZero (n + m)]

namespace Flip

variable {F G : Flip m n} {a b : ℤ → ℤ}

theorem exists_reflect (h : F.IsLift a b) :
    ∃ G : Flip n m, G.IsLift (fun i => i - b i) fun i => i - a i := by
  refine exists_flip_isLift (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => ?_
  · have := h.low_add i
    rw [add_comm m n] at this
    rw [this]
    push_cast
    ring
  · have := h.high_add i
    rw [add_comm m n] at this
    rw [this]
    push_cast
    ring
  · have := h.le i
    omega
  · have := h.high_succ_le_low i
    omega
  · have := h.high_le_low_succ i
    omega

/-- **The reflection of a flip** at the line `x = y`. It exchanges northbound and eastbound edges
and northwestern and southeastern corners. -/
noncomputable def reflect (F : Flip m n) : Flip n m :=
  (exists_reflect F.exists_isLift.choose_spec.choose_spec).choose

/-- The first coordinates of the vertices of a front are the second coordinates of the vertices of
the reflected front. -/
theorem IsLift.reflect (h : F.IsLift a b) :
    F.reflect.IsLift (fun i => i - b i) fun i => i - a i := by
  have h₀ := F.exists_isLift.choose_spec.choose_spec
  obtain ⟨k, hk, hk'⟩ := h₀.eq_add h
  have h₁ := (exists_reflect h₀).choose_spec.add_const (-k)
  have h₂ : (fun i => i - b i) = fun i =>
      i - F.exists_isLift.choose_spec.choose i + -k := funext fun i => by
    rw [congrFun hk' i]
    ring
  have h₃ : (fun i => i - a i) = fun i => i - F.exists_isLift.choose i + -k := funext fun i => by
    rw [congrFun hk i]
    ring
  rw [h₂, h₃]
  exact h₁

theorem reflect_reflect (F : Flip m n) : F.reflect.reflect = F := by
  obtain ⟨a, b, h⟩ := F.exists_isLift
  refine h.reflect.reflect.unique ?_
  simpa using h

theorem reflect_mono (h : F ≤ G) : F.reflect ≤ G.reflect := by
  obtain ⟨a', b', hG⟩ := G.exists_isLift
  obtain ⟨a, b, hF, h₁, h₂⟩ := hG.exists_below h
  exact hF.reflect.le_of hG.reflect (fun i => sub_le_sub_left (h₂ i) _)
    fun i => sub_le_sub_left (h₁ i) _

/-- The reflection is an isomorphism of the partial orders of flips. -/
noncomputable def reflectIso (m n : ℕ) [NeZero (m + n)] [NeZero (n + m)] :
    Flip m n ≃o Flip n m where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_reflect
  right_inv := reflect_reflect
  map_rel_iff' {F G} := ⟨fun h => by
    simpa only [Equiv.coe_fn_mk, reflect_reflect] using reflect_mono h, reflect_mono⟩

end Flip

omit [NeZero (n + m)] in
/-- For `g = 1` there is no condition: the complex consists of all flips. -/
theorem frontComplex_one : frontComplex m n 1 = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ => hasLegs_of_le_one le_rfl

/-- **The complexes `TF_{m,n,1}` and `TF_{n,m,1}` are isomorphic.** -/
noncomputable def reflectIso (m n : ℕ) [NeZero (m + n)] [NeZero (n + m)] :
    frontComplex m n 1 ≃o frontComplex n m 1 :=
  (Set.orderIsoOfEq _ _ frontComplex_one).trans <| OrderIso.Set.univ.trans <|
    (Flip.reflectIso m n).trans <| OrderIso.Set.univ.symm.trans <|
      Set.orderIsoOfEq _ _ frontComplex_one.symm

end Reflect

/-- **The complexes `Φ_{m,N,1}` and `Φ_{N-m,N,1}` are isomorphic.** -/
theorem nonempty_circularCell_one_iso {N : ℕ} (hN : 3 ≤ N) (hm : m ≤ N) :
    Nonempty (CircularCell m N 1 ≃o CircularCell (N - m) N 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  have : NeZero (m + n) := ⟨by omega⟩
  have : NeZero (n + m) := ⟨by omega⟩
  have key : ∀ N, N = n + m → Nonempty (CircularCell m (m + n) 1 ≃o CircularCell n N 1) := by
    rintro _ rfl
    exact ⟨(circularIso hN le_rfl (Or.inr (by omega))).symm.trans <| (reflectIso m n).trans <|
      circularIso (by omega) le_rfl (Or.inr (by omega))⟩
  exact key _ (add_comm _ _)

/-! ### Equidistant selections -/

section Points

variable [NeZero (m + n)] {S : Finset (ZMod (m + n))} {b : ℤ → ℤ}

/-- For `m g = m + n` the height increases by exactly `1` in `g` steps. -/
theorem IsHeight.add_of_mul_eq (h : IsHeight S b) (hS : #S = m) (hg : m * g = m + n)
    (hlegs : HasLegs g S) (i : ℤ) : b (i + g) = b i + 1 := by
  have h₁ := h.hasLegs_iff.1 hlegs
  have h₂ : ∀ k : ℕ, ∀ i, b (i + k * g) ≤ b i + k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro i
      have := h₁ (i + k * g)
      have := ih i
      rw [show i + ((k + 1 : ℕ) : ℤ) * g = i + k * g + g by push_cast; ring]
      push_cast
      omega
  have hm : m ≠ 0 := by
    rintro rfl
    have := Nat.pos_of_neZero (0 + n)
    omega
  refine le_antisymm (h₁ i) ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h₃ := h₂ k (i + g)
  have h₄ := h.add_period' hS i
  rw [← hg, show i + (((k + 1) * g : ℕ) : ℤ) = i + g + k * g by push_cast; ring] at h₄
  push_cast at h₄
  omega

/-- **All cells of `TF_{m,n,g}` are vertices if `m g = m + n` and `m ≥ 2`.** -/
theorem dim_eq_zero_of_mul_eq (hm : 2 ≤ m) (hg : m * g = m + n) {F : Flip m n}
    (hF : F ∈ frontComplex m n g) : F.dim = 0 := by
  rw [Flip.dim, card_eq_zero, eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨a, b, h⟩ := F.exists_isLift
  obtain ⟨i, rfl⟩ := exists_int z
  have hK : {(i : ZMod (m + n))} ⊆ F.corners := singleton_subset_iff.2 hz
  have hS : flipAt F.north {(i : ZMod (m + n))} ∈ F.members := Flip.mem_members.2 ⟨_, hK, rfl⟩
  have h₁ := (h.isHeight_flipAt hK).add_of_mul_eq (Flip.card_of_mem_members hS) hg (hF _ hS) i
  have h₂ := h.height.add_of_mul_eq F.card_north hg (hF _ (Flip.mem_members.2
    ⟨∅, empty_subset _, flipAt_empty _⟩)) i
  have hi : ((i + g : ℤ) : ZMod (m + n)) ∉ ({(i : ZMod (m + n))} : Finset _) := by
    rw [mem_singleton, Int.cast_add, Int.cast_natCast, add_eq_left, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hg0 : 0 < g := Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at hg
      omega
    have := Nat.le_of_dvd hg0 hdvd
    rw [← hg] at this
    have := Nat.mul_le_mul_right g hm
    omega
  rw [ite_eq_right hi, ite_eq_left (mem_singleton_self _)] at h₁
  omega

theorem add_self_ediv (hg0 : 0 < g) (x : ℤ) : (x + g) / g = x / g + 1 := by
  have := Int.add_mul_ediv_right x 1 (Nat.cast_pos (α := ℤ).2 hg0).ne'
  rwa [one_mul] at this

/-- For `g ≥ 1` and `m g = m + n` the front whose vertex `i` has the height `⌊(i + r) / g⌋`. -/
theorem exists_isHeight_ediv (hg0 : 0 < g) (hg : m * g = m + n) (r : ℤ) :
    ∃ S : Finset (ZMod (m + n)), IsHeight S (fun i => (i + r) / g) ∧ #S = m := by
  have hg0' : (0 : ℤ) < g := by exact_mod_cast hg0
  refine exists_isHeight_of_steps (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [← hg, show i + ((m * g : ℕ) : ℤ) + r = i + r + m * g by push_cast; ring,
      Int.add_mul_ediv_right _ _ hg0'.ne']
  · exact Int.ediv_le_ediv hg0' (by omega)
  · rw [← add_self_ediv hg0]
    exact Int.ediv_le_ediv hg0' (by omega)

omit [NeZero (m + n)] in
/-- The height functions of the fronts with horizontal legs of length `g`. -/
theorem IsHeight.eq_ediv (h : IsHeight S b) (hg0 : 0 < g) (hb : ∀ i, b (i + g) = b i + 1) :
    ∃ r : ℕ, r < g ∧ ∃ k, ∀ i, b i = (i + r) / g + k := by
  have hg0' : (0 : ℤ) < g := by exact_mod_cast hg0
  -- a northbound edge
  obtain ⟨e, he⟩ : ∃ e, b (e + 1) = b e + 1 := by
    by_contra! hne
    have h₁ : ∀ i, b (i + 1) = b i := fun i => by
      have := hne i
      have := h.le_succ i
      have := h.succ_le i
      omega
    have h₂ : ∀ j : ℕ, b j = b 0 := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.cast_succ, h₁, ih]
    have := hb 0
    rw [zero_add, h₂] at this
    omega
  have hb' : ∀ (q : ℤ) (i : ℤ), b (i + q * g) = b i + q := fun q i => by
    induction q using Int.induction_on generalizing i with
    | zero => simp
    | succ q ih => rw [show i + ((q : ℤ) + 1) * g = i + q * g + g by ring, hb, ih]; ring
    | pred q ih =>
      have := hb (i + (-q - 1) * g)
      rw [show i + (-(q : ℤ) - 1) * g + g = i + -q * g by ring, ih] at this
      omega
  have key : ∀ i, b i = (i - (e + 1)) / g + (b e + 1) := fun i => by
    have h₁ := Int.emod_add_mul_ediv (i - (e + 1)) g
    have h₂ := Int.emod_nonneg (i - (e + 1)) hg0'.ne'
    have h₃ := Int.emod_lt_of_pos (i - (e + 1)) hg0'
    have h₄ := hb' ((i - (e + 1)) / g) (e + 1 + (i - (e + 1)) % g)
    rw [show e + 1 + (i - (e + 1)) % g + (i - (e + 1)) / g * g = i by linarith] at h₄
    have h₅ := h.mono (show e + 1 ≤ e + 1 + (i - (e + 1)) % g by omega)
    have h₆ := h.mono (show e + 1 + (i - (e + 1)) % g ≤ e + g by omega)
    rw [hb] at h₆
    omega
  have hr := Int.emod_nonneg (-(e + 1)) hg0'.ne'
  have hr' := Int.emod_lt_of_pos (-(e + 1)) hg0'
  refine ⟨((-(e + 1)) % g).toNat, by omega, (-(e + 1)) / g + (b e + 1), fun i => ?_⟩
  have := Int.emod_add_mul_ediv (-(e + 1)) g
  have h₁ := Int.add_mul_ediv_right (i + -(e + 1) % (g : ℤ)) (-(e + 1) / (g : ℤ)) hg0'.ne'
  rw [show i + -(e + 1) % (g : ℤ) + -(e + 1) / (g : ℤ) * g = i - (e + 1) by linarith] at h₁
  rw [key, Int.toNat_of_nonneg hr, h₁]
  ring

/-- **For `m ≥ 2` and `m g = m + n` the complex of torus fronts consists of `g` points.** -/
theorem card_frontComplex_of_mul_eq (hm : 2 ≤ m) (hg : m * g = m + n) :
    Nat.card (frontComplex m n g) = g := by
  have hg0 : 0 < g := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hg
    omega
  have hg0' : (0 : ℤ) < g := by exact_mod_cast hg0
  choose S hS hcard using exists_isHeight_ediv (m := m) (n := n) hg0 hg
  have hmem : ∀ r, vertex (S r) (hcard r) ∈ frontComplex m n g := fun r => by
    rw [vertex_mem_frontComplex_iff, (hS r).hasLegs_iff]
    intro i
    rw [show i + (g : ℤ) + r = i + r + g by ring, add_self_ediv hg0]
  let f : Fin g → frontComplex m n g := fun r => ⟨_, hmem r.val⟩
  have hf : Function.Bijective f := by
    constructor
    · intro r s hrs
      have h₁ : S r.val = S s.val := congrArg Flip.north (congrArg Subtype.val hrs)
      have h₂ := (hS r.val).eq_add (h₁ ▸ hS s.val)
      have hr : ((r.val : ℤ)) < g := by exact_mod_cast r.2
      have hs : ((s.val : ℤ)) < g := by exact_mod_cast s.2
      have h₀ : ((0 : ℤ) + s.val) / g - (0 + r.val) / g = 0 := by
        rw [zero_add, zero_add, Int.ediv_eq_zero_of_lt (by omega) hr,
          Int.ediv_eq_zero_of_lt (by omega) hs, sub_zero]
      simp only [h₀, add_zero] at h₂
      by_contra hne
      have hne' : r.val ≠ s.val := fun h => hne (Fin.ext h)
      have h₃ := h₂ (g - r.val)
      have h₄ := h₂ (g - s.val)
      rw [sub_add_cancel, Int.ediv_self hg0'.ne'] at h₃ h₄
      have h₅ : ∀ x : ℤ, 0 ≤ x → x < g → x / g ≠ 1 := fun x hx hx' => by
        rw [Int.ediv_eq_zero_of_lt hx hx']
        exact zero_ne_one
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact h₅ (g - s.val + r.val) (by omega) (by omega) h₄.symm
      · exact h₅ (g - r.val + s.val) (by omega) (by omega) h₃
    · rintro ⟨F, hF⟩
      have h₁ := isHeight_height F.north
      have h₂ := h₁.add_of_mul_eq F.card_north hg (hF _ F.north_mem_members)
      obtain ⟨r, hr, k, hk⟩ := h₁.eq_ediv hg0 h₂
      refine ⟨⟨r, hr⟩, Subtype.ext (Flip.ext ?_ ?_)⟩
      · refine ((hS r).add_const k).unique ?_
        rwa [← show height F.north = fun i => (i + r) / g + k from funext hk]
      · exact (card_eq_zero.1 (dim_eq_zero_of_mul_eq hm hg hF)).symm
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_fin]

end Points

/-- **For `m ≥ 2` the complex `Φ_{m,mg,g}` consists of `g` points.** -/
theorem card_circularCell_of_mul_eq (hm : 2 ≤ m) (hN : 3 ≤ m * g) :
    Nat.card (CircularCell m (m * g) g) = g ∧ ∀ c : CircularCell m (m * g) g, c.dim = 0 := by
  have hg0 : 1 ≤ g := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hN
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right m hg0)
  have key : ∀ N, N = m + n →
      Nat.card (CircularCell m N g) = g ∧ ∀ c : CircularCell m N g, c.dim = 0 := by
    rintro _ rfl
    have : NeZero (m + n) := ⟨by omega⟩
    let e := circularIso (m := m) (n := n) (g := g) (by omega) hg0 (Or.inl hm)
    refine ⟨by rw [← Nat.card_congr e.toEquiv, card_frontComplex_of_mul_eq hm hn], fun c => ?_⟩
    obtain ⟨F, rfl⟩ := e.surjective c
    rw [dim_circularIso, dim_eq_zero_of_mul_eq hm hn F.2]
  exact key _ hn

end TopComb.TorusFront
