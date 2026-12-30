module

public import TopComb.GroupTheory.BinaryAlternatingThree
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Central extensions from Carmichael's relations up to a central subgroup, and the triple cover

Let `c` be a central element of a group `H`, and let `x_i` be elements of `H` that satisfy
Carmichael's relations for the alternating group of `α` up to powers of `c`: `x_i³ = 1` and
`(x_i x_j)²` is a power of `c`. Then `(a b i) ↦ x_i` defines a homomorphism from the alternating
group to `H / ⟨c⟩`, and the pullback of `H` along this homomorphism is a central extension
with the kernel `⟨c⟩` (`exists_extension_of_relations`).

`TripleCover.gen` gives such elements for seven letters and `c` of order three. They are
permutations of `15 · 3` points; the group that they generate is the triple cover `3.A₇`, and the
first four generate `3.A₆` (this is only the motivation and is not used). In the extensions
that they define the lifts of two disjoint 3-cycles do not commute, and so the second cohomology of
the binary alternating groups on six and seven letters with coefficients `ℤ/3` is not zero.

* `TripleCover.exists_extension`: the central extension of the binary alternating group.
-/

@[expose] public section

open Equiv Equiv.Perm Subgroup

namespace TopComb.StarCycle

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
/-- A 3-cycle that is disjoint from `a` and `b` in terms of the 3-cycles `(a b i)`. -/
theorem cycle_eq_word {a b d e f : α} (hab : a ≠ b) (hd : d ≠ a ∧ d ≠ b) (he : e ≠ a ∧ e ≠ b)
    (hf : f ≠ a ∧ f ≠ b) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    cycle d e f = cycle a b d * cycle a b e * cycle a b f * (cycle a b d * cycle a b e)⁻¹ := by
  rw [conj_cycle, cycle_mul_cycle hab hd.1.symm he.1.symm hd.2.symm he.2.symm hde]
  congr 1
  · rw [Perm.mul_apply, swap_apply_of_ne_of_ne hab he.1.symm, swap_apply_left]
  · rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne he.1 hde.symm]
  · rw [Perm.mul_apply, swap_apply_of_ne_of_ne hf.2 hef.symm, swap_apply_of_ne_of_ne hf.1 hdf.symm]

/-- **The central extension that is defined by Carmichael's relations up to a central element.** The
last part gives a lift in the extension for every product of the 3-cycles `(a b i)`. -/
theorem IsBinaryCover.exists_extension_of_relations {G H : Type} [Group G] [Group H]
    {π : G →* Perm α} {ζ : G} (hπ : IsBinaryCover π ζ) {c : H} (hc : c ∈ center H) {a b : α}
    (hab : a ≠ b) (x : α → H) (h3 : ∀ i, i ≠ a → i ≠ b → x i ^ 3 = 1)
    (h2 : ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → i ≠ j → (x i * x j) ^ 2 ∈ zpowers c) :
    ∃ (E : Type) (_ : Group E) (q : E →* G) (r : E →* H), Function.Surjective q ∧
      q.ker ≤ center E ∧ Nat.card q.ker = orderOf c ∧
      ∀ (g : G) (h : H), (π g, h) ∈ closure ((fun i => (cycle a b i, x i)) '' {i | i ≠ a ∧ i ≠ b}) →
        ∃ y : E, q y = g ∧ r y = h := by
  have hn : (zpowers c).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have h1 : n ∈ center H := zpowers_le.2 hc hn
    rwa [mem_center_iff.1 h1 g, mul_inv_cancel_right]
  let m : H →* H ⧸ zpowers c := QuotientGroup.mk' _
  let y : α → Perm α × (H ⧸ zpowers c) := fun i => (cycle a b i, m (x i))
  let S : Finset α := {a, b}ᶜ
  have hS : ∀ i, i ∈ S ↔ i ≠ a ∧ i ≠ b := fun i => by simp [S]
  let D := closure (y '' S)
  have hD : ∀ z ∈ D, z.1 = 1 → z = 1 := by
    intro z hz h1
    refine eq_one_of_mem_closure (a := a) (b := b) (MonoidHom.fst _ _) y S (by simp [S])
      (by simp [S]) (fun i hi => ?_) (fun i hi j hj hij => ?_) (fun i _ => rfl) hz h1
    · have hi := (hS i).1 hi
      refine Prod.ext ((isThreeCycle_cycle hab hi.1.symm hi.2.symm).orderOf ▸
        pow_orderOf_eq_one (cycle a b i)) ?_
      change m (x i) ^ 3 = 1
      rw [← map_pow, h3 i hi.1 hi.2, map_one]
    · have hi := (hS i).1 hi
      have hj := (hS j).1 hj
      refine Prod.ext ?_ ?_
      · change (cycle a b i * cycle a b j) ^ 2 = 1
        rw [cycle_mul_cycle hab hi.1.symm hj.1.symm hi.2.symm hj.2.symm hij,
          (Disjoint.commute (disjoint_swap_swap
            (by simp [hi.1.symm, hj.1.symm, hi.2, hj.2.symm, hij, hab]))).mul_pow, pow_two,
          swap_mul_self, pow_two, swap_mul_self, one_mul]
      · change (m (x i) * m (x j)) ^ 2 = 1
        rw [← map_mul, ← map_pow]
        exact (QuotientGroup.eq_one_iff _).2 (h2 i j hi.1 hi.2 hj.1 hj.2 hij)
  let E : Subgroup (G × H) := D.comap (π.prodMap m)
  let q : E →* G := (MonoidHom.fst G H).comp E.subtype
  have hker : ∀ z : E, q z = 1 → z.1.2 ∈ zpowers c := by
    intro z hz
    have h1 := hD _ z.2 (by
      change π (q z) = 1
      rw [hz, map_one])
    exact (QuotientGroup.eq_one_iff _).1 (congrArg Prod.snd h1)
  have hmem : ∀ h ∈ zpowers c, ((1 : G), h) ∈ E := by
    intro h hh
    have h1 : (π.prodMap m) ((1 : G), h) = 1 :=
      Prod.ext (map_one π) ((QuotientGroup.eq_one_iff _).2 hh)
    exact mem_comap.2 (h1 ▸ one_mem D)
  refine ⟨E, inferInstance, q, (MonoidHom.snd G H).comp E.subtype, fun g => ?_, fun z hz => ?_, ?_,
    fun g h hgh => ?_⟩
  · have h1 : D.map (MonoidHom.fst _ _) = alternatingGroup α := by
      rw [MonoidHom.map_closure, Set.image_image, ← closure_cycle hab]
      congr 1
      exact congrArg (Set.image _) (Set.ext hS)
    obtain ⟨⟨σ, t⟩, hz, h2⟩ := h1.symm ▸ (hπ.range_eq ▸ ⟨g, rfl⟩ : π g ∈ alternatingGroup α)
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective _ t
    obtain rfl : σ = π g := h2
    exact ⟨⟨(g, h), hz⟩, rfl⟩
  · refine mem_center_iff.2 fun w => Subtype.ext (Prod.ext ?_ ?_)
    · change w.1.1 * q z = q z * w.1.1
      rw [MonoidHom.mem_ker.1 hz, mul_one, one_mul]
    · exact mem_center_iff.1 (zpowers_le.2 hc (hker z hz)) _
  · rw [← Nat.card_zpowers]
    refine Nat.card_congr ⟨fun z => ⟨z.1.1.2, hker z.1 z.2⟩,
      fun h => ⟨⟨((1 : G), h.1), hmem _ h.2⟩, rfl⟩, fun z => ?_, fun _ => rfl⟩
    exact Subtype.ext (Subtype.ext (Prod.ext (MonoidHom.mem_ker.1 z.2).symm rfl))
  · refine ⟨⟨(g, h), mem_comap.2 ?_⟩, rfl, rfl⟩
    have h1 := mem_map_of_mem ((MonoidHom.id (Perm α)).prodMap m) hgh
    rw [MonoidHom.map_closure, Set.image_image] at h1
    have h4 : (S : Set α) = {i | i ≠ a ∧ i ≠ b} := Set.ext hS
    change (π g, m h) ∈ closure (y '' S)
    rw [h4]
    exact h1

/-- If in `exists_extension_of_relations` the words for two disjoint 3-cycles do not commute, then
the lifts of these 3-cycles do not commute. -/
theorem IsBinaryCover.exists_extension_not_commute {G H : Type} [Group G] [Group H]
    {π : G →* Perm α} {ζ : G} (hπ : IsBinaryCover π ζ) {z : H} (hz : z ∈ center H)
    {a b c d e f : α} (hab : a ≠ b) (hc : c ≠ a ∧ c ≠ b) (hd : d ≠ a ∧ d ≠ b) (he : e ≠ a ∧ e ≠ b)
    (hf : f ≠ a ∧ f ≠ b) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (x : α → H) (h3 : ∀ i, i ≠ a → i ≠ b → x i ^ 3 = 1)
    (h2 : ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → i ≠ j → (x i * x j) ^ 2 ∈ zpowers z)
    (hne : x c * (x d * x e * x f * (x d * x e)⁻¹) ≠ x d * x e * x f * (x d * x e)⁻¹ * x c)
    {u v : G} (hu : π u = cycle a b c) (hv : π v = cycle d e f) :
    ∃ (E : Type) (_ : Group E) (q : E →* G), Function.Surjective q ∧ q.ker ≤ center E ∧
      Nat.card q.ker = orderOf z ∧ ∃ s t, q s = u ∧ q t = v ∧ s * t ≠ t * s := by
  obtain ⟨E, _, q, r, hq, hc', hcard, hr⟩ := hπ.exists_extension_of_relations hz hab x h3 h2
  have hx : ∀ i, i ≠ a ∧ i ≠ b → (cycle a b i, x i) ∈
      closure ((fun i => (cycle a b i, x i)) '' {i | i ≠ a ∧ i ≠ b}) := fun i hi =>
    subset_closure ⟨i, hi, rfl⟩
  have hde' := mul_mem (hx d hd) (hx e he)
  have hw := mul_mem (mul_mem hde' (hx f hf)) (inv_mem hde')
  rw [Prod.mk_mul_mk, Prod.mk_mul_mk, Prod.inv_mk, Prod.mk_mul_mk,
    ← cycle_eq_word hab hd he hf hde hdf hef, ← hv] at hw
  obtain ⟨s, hs, hs'⟩ := hr u (x c) (by rw [hu]; exact hx c hc)
  obtain ⟨t, ht, ht'⟩ := hr v (x d * x e * x f * (x d * x e)⁻¹) hw
  refine ⟨E, _, q, hq, hc', hcard, s, t, hs, ht, fun h => hne ?_⟩
  rw [← hs', ← ht', ← map_mul, h, map_mul]

namespace TripleCover

/-- The action of the five generators on the fifteen blocks. -/
def base : Fin 5 → Fin 15 → Fin 15 :=
  ![![1, 4, 9, 12, 0, 13, 10, 5, 3, 11, 14, 2, 8, 7, 6],
    ![2, 6, 10, 8, 13, 14, 7, 1, 12, 4, 0, 5, 3, 9, 11],
    ![3, 7, 11, 5, 14, 0, 1, 6, 10, 2, 13, 9, 4, 8, 12],
    ![4, 0, 7, 6, 1, 11, 9, 12, 13, 3, 8, 14, 2, 10, 5],
    ![5, 8, 12, 0, 9, 3, 14, 2, 11, 13, 6, 1, 7, 4, 10]]

/-- The translations of the fibres. -/
def shift : Fin 5 → Fin 15 → Fin 3 :=
  ![![0, 0, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 2, 0, 0],
    ![0, 0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 0],
    ![0, 0, 1, 2, 0, 1, 1, 2, 2, 0, 0, 2, 0, 1, 0],
    ![0, 0, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0]]

/-- The action of a generator on the 45 points. -/
def act (i : Fin 5) (p : Fin 15 × Fin 3) : Fin 15 × Fin 3 := (base i p.1, p.2 + shift i p.1)

theorem act_cube : ∀ i p, act i (act i (act i p)) = p := by decide +kernel

/-- `(x_i x_j)² = c^(relation i j)`. -/
def relation : Fin 5 → Fin 5 → Fin 3 :=
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 1, 2], ![0, 0, 0, 2, 1], ![0, 1, 2, 0, 0], ![0, 2, 1, 0, 0]]

theorem act_sq : ∀ i j, i ≠ j → ∀ p, act i (act j (act i (act j p))) =
    (p.1, p.2 + relation i j) := by decide +kernel

/-- The central permutation, which translates all fibres by one. -/
def centre : Perm (Fin 15 × Fin 3) where
  toFun p := (p.1, p.2 + 1)
  invFun p := (p.1, p.2 - 1)
  left_inv p := by simp
  right_inv p := by simp

theorem centre_pow (k : ℕ) (p : Fin 15 × Fin 3) :
    (centre ^ k) p = (p.1, p.2 + Fin.ofNat 3 k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    refine Prod.ext rfl (Fin.ext ?_)
    simp [centre, Fin.val_add, add_assoc]

theorem centre_cube : centre ^ 3 = 1 := by
  ext p : 1
  rw [centre_pow]
  exact Prod.ext rfl (add_zero _)

theorem centre_ne_one : centre ≠ 1 := fun h =>
  absurd (congrArg (fun σ : Perm (Fin 15 × Fin 3) => σ (0, 0)) h) (by decide)

/-- The generators as permutations of the 45 points. -/
def perm (i : Fin 5) : Perm (Fin 15 × Fin 3) where
  toFun := act i
  invFun p := act i (act i p)
  left_inv := act_cube i
  right_inv := act_cube i

theorem perm_mem (i : Fin 5) : perm i ∈ centralizer {centre} := by
  refine mem_centralizer_singleton_iff.2 (Equiv.ext fun p => ?_)
  exact Prod.ext rfl (add_right_comm _ _ _)

/-- The group in which the generators lie: the permutations that commute with `centre`. -/
abbrev Ambient : Type := centralizer {centre}

/-- The element `x_k` for the letter `k ≥ 2`. -/
def gen (k : ℕ) : Ambient :=
  if h : 2 ≤ k ∧ k < 7 then ⟨perm ⟨k - 2, by omega⟩, perm_mem _⟩ else 1

/-- The central element of order three. -/
def z : Ambient := ⟨centre, mem_centralizer_singleton_iff.2 rfl⟩

theorem z_mem_center : z ∈ center Ambient :=
  mem_center_iff.2 fun g => Subtype.ext (mem_centralizer_singleton_iff.1 g.2)

theorem orderOf_z : orderOf z = 3 :=
  orderOf_eq_prime (Subtype.ext centre_cube) fun h => centre_ne_one (congrArg Subtype.val h)

theorem gen_cube (k : ℕ) : gen k ^ 3 = 1 := by
  rw [gen]
  split_ifs
  · exact Subtype.ext (Equiv.ext fun p => act_cube _ p)
  · exact one_pow 3

theorem gen_sq {k l : ℕ} (hk : 2 ≤ k ∧ k < 7) (hl : 2 ≤ l ∧ l < 7) (hkl : k ≠ l) :
    (gen k * gen l) ^ 2 ∈ zpowers z := by
  rw [gen, gen, dite_eq_left hk, dite_eq_left hl]
  refine mem_zpowers_iff.2
    ⟨(relation ⟨k - 2, by omega⟩ ⟨l - 2, by omega⟩ : ℕ), Subtype.ext (Equiv.ext fun p => ?_)⟩
  rw [zpow_natCast]
  refine (centre_pow _ p).trans (Eq.trans ?_ (act_sq _ _ ?_ p).symm)
  · rw [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  · exact fun h => hkl (by have := Fin.mk.inj h; omega)

/-- The lifts of `(0 1 2)` and `(3 4 5)` do not commute. -/
theorem gen_not_commute : gen 2 * (gen 3 * gen 4 * gen 5 * (gen 3 * gen 4)⁻¹) ≠
    gen 3 * gen 4 * gen 5 * (gen 3 * gen 4)⁻¹ * gen 2 := by
  intro h
  have h1 := congrArg (fun g : Ambient => g.1 (0, 0)) h
  revert h1
  decide +kernel

/-- **A central extension of the binary alternating group on six or seven letters** by a group of
order three in which the lifts of `(0 1 2)` and `(3 4 5)` do not commute. -/
theorem exists_extension {N : ℕ} (hN : 6 ≤ N) (hN' : N ≤ 7) {G : Type} [Group G]
    {π : G →* Perm (Fin N)} {ζ : G} (hπ : IsBinaryCover π ζ) {u v : G}
    (hu : π u = cycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)
    (hv : π v = cycle ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩) :
    ∃ (E : Type) (_ : Group E) (q : E →* G), Function.Surjective q ∧ q.ker ≤ center E ∧
      Nat.card q.ker = 3 ∧ ∃ a b, q a = u ∧ q b = v ∧ a * b ≠ b * a := by
  have hle : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → i ≠ ⟨1, by omega⟩ → 2 ≤ i.val ∧ i.val < 7 := by
    intro i h0 h1
    have h0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
    have h1 : i.val ≠ 1 := fun h => h1 (Fin.ext h)
    omega
  have h := hπ.exists_extension_not_commute z_mem_center
    (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (c := ⟨2, by omega⟩) (d := ⟨3, by omega⟩)
    (e := ⟨4, by omega⟩) (f := ⟨5, by omega⟩) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (fun i : Fin N => gen i.val)
    (fun i _ _ => gen_cube _) (fun i j hi hi' hj hj' hij =>
      gen_sq (hle i hi hi') (hle j hj hj') fun h => hij (Fin.ext h)) gen_not_commute hu hv
  rwa [orderOf_z] at h

end TripleCover

end TopComb.StarCycle
