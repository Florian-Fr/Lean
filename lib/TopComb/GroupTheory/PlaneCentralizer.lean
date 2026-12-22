module

public import TopComb.GroupTheory.PlaneLines

/-!
# The action of a nilpotent group on a normal plane

A noncentral normal plane N meets the center in a line, and N is central
modulo that line. A noncentral element x of N and this line generate N.
The commutator with x maps G onto the central line, with kernel the
centralizer of N. This subgroup of index p normalizes every line, and
is the full normalizer of each noncentral line.
-/

@[expose] public section

namespace TopComb.BorelSmith

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    {N : Subgroup G}

private theorem card_of_proper_plane {L : Subgroup G} (hN : Nat.card N = p ^ 2)
    (hlt : L < N) (hne : L ≠ ⊥) : Nat.card L = p := by
  obtain ⟨i, hi, hc⟩ := (Nat.dvd_prime_pow hp.out).mp
    (hN ▸ card_dvd_of_le hlt.le : Nat.card L ∣ p ^ 2)
  interval_cases i
  · exact (hne (card_eq_one.mp (by simpa using hc))).elim
  · simpa using hc
  · exact ((card_lt_of_lt hlt).ne (hc.trans hN.symm)).elim

private theorem eq_of_prime_order {L K : Subgroup G} (hle : L ≤ K)
    (hK : Nat.card K = p) (hL : L ≠ ⊥) : L = K := by
  rcases (Nat.dvd_prime hp.out).mp (hK ▸ card_dvd_of_le hle : Nat.card L ∣ p) with h | h
  · exact (hL (card_eq_one.mp h)).elim
  exact eq_of_le_of_card_ge hle (hK.trans h.symm).le

omit [Finite G] in
private theorem central_implies_normalizer {L : Subgroup G} (h : L ≤ center G) :
    normalizer (L : Set G) = ⊤ := by
  apply normalizer_eq_top_iff.mpr
  exact ⟨fun x hx g => by rw [mem_center_iff.mp (h hx) g, mul_inv_cancel_right]; exact hx⟩

variable [Group.IsNilpotent G] [N.Normal]

private theorem central_image (hN : Nat.card N = p ^ 2) (hn : ¬ N ≤ center G) :
    Nat.card (N ⊓ center G : Subgroup G) = p ∧
      N.map (QuotientGroup.mk' (center G)) ≤ center (G ⧸ center G) := by
  have hne : N ≠ ⊥ := by rintro rfl; exact hn bot_le
  have hc := card_of_proper_plane hN (lt_of_le_of_ne inf_le_left
    (fun he => hn (inf_eq_left.mp he))) (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  refine ⟨hc, ?_⟩
  let π := QuotientGroup.mk' (center G)
  let f := π.comp N.subtype
  have hk : f.ker.map N.subtype = N ⊓ center G := by
    change (π.ker.comap N.subtype).map N.subtype = _
    rw [map_comap_eq, range_subtype, QuotientGroup.ker_mk']
  have hr : f.range = N.map π := by rw [MonoidHom.range_comp, range_subtype]
  have hc' : Nat.card (N.map π) = p := by
    have he := card_ker_mul_card_range f
    rw [← card_map_of_injective N.subtype_injective, hk, hc, hr, hN, sq] at he
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos he
  have hs : N.map π ≠ ⊥ := fun h => hp.out.ne_one (hc'.symm.trans (card_eq_one.mpr h))
  have : (N.map π).Normal := Normal.map inferInstance π (QuotientGroup.mk'_surjective _)
  exact inf_eq_left.mp (eq_of_prime_order inf_le_left hc'
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hs))

/-- Commutation modulo the central line. -/
theorem plane_commutator_central (hN : Nat.card N = p ^ 2) (hn : ¬ N ≤ center G)
    {x : G} (hx : x ∈ N) (g : G) : g * x * g⁻¹ * x⁻¹ ∈ center G := by
  let π := QuotientGroup.mk' (center G)
  have he := mem_center_iff.mp ((central_image hN hn).2 (mem_map_of_mem π hx)) (π g)
  rw [← show π.ker = center G from QuotientGroup.ker_mk' _, MonoidHom.mem_ker]
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, he, mul_inv_cancel_right, mul_inv_cancel]

omit [Group.IsNilpotent G] [N.Normal] in
private theorem centralizer_test (hN : Nat.card N = p ^ 2)
    (hc : Nat.card (N ⊓ center G : Subgroup G) = p)
    {x : G} (hx : x ∈ N) (hn : x ∉ center G) (g : G) :
    g ∈ centralizer (N : Set G) ↔ g * x = x * g := by
  refine ⟨fun h => (mem_centralizer_iff.mp h x hx).symm, fun he => ?_⟩
  let S := N ⊓ centralizer ({g} : Set G)
  have hle : N ⊓ center G ≤ S := inf_le_inf_left _ (center_le_centralizer _)
  have hs : x ∈ S := ⟨hx, mem_centralizer_iff.mpr (by simpa using he)⟩
  have hlt : N ⊓ center G < S :=
    lt_of_le_of_ne hle (fun h => hn (show x ∈ N ⊓ center G from h.symm ▸ hs).2)
  have heq : S = N := by
    by_contra h
    have hne : S ≠ ⊥ := fun hzero => not_lt_bot (hlt.trans_eq hzero)
    exact (card_lt_of_lt hlt).ne (hc.trans (card_of_proper_plane hN
      (lt_of_le_of_ne inf_le_left h) hne).symm)
  exact mem_centralizer_iff.mpr fun y hy =>
    (mem_centralizer_iff.mp (show y ∈ S from heq.symm ▸ hy).2 g rfl).symm

/-- A noncentral plane has a centralizer of index p. -/
theorem index_centralizer_plane (hN : Nat.card N = p ^ 2) (hn : ¬ N ≤ center G) :
    (centralizer (N : Set G)).index = p := by
  obtain ⟨x, hx, hx'⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  have hc := (central_image hN hn).1
  let d : G →* G :=
    { toFun := fun g => g * x * g⁻¹ * x⁻¹
      map_one' := by simp
      map_mul' := fun a b => by
        calc
          _ = a * (b * x * b⁻¹ * x⁻¹) * x * a⁻¹ * x⁻¹ := by group
          _ = _ := by
            rw [mem_center_iff.mp (plane_commutator_central hN hn hx b) a]
            rw [mem_center_iff.mp (plane_commutator_central hN hn hx b) (a * x * a⁻¹ * x⁻¹)]
            group }
  have hk : d.ker = centralizer (N : Set G) := by
    ext g
    rw [centralizer_test hN hc hx hx', MonoidHom.mem_ker]
    change g * x * g⁻¹ * x⁻¹ = 1 ↔ _
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  have hd : d.range ≤ N ⊓ center G := by
    rintro _ ⟨g, rfl⟩
    exact ⟨N.mul_mem (Normal.conj_mem x hx g) (N.inv_mem hx),
      plane_commutator_central hN hn hx g⟩
  have he : d.range ≠ ⊥ := by
    intro h
    apply hx'
    refine mem_center_iff.mpr fun g => (centralizer_test hN hc hx hx' g).mp ?_
    rw [← hk, MonoidHom.mem_ker, ← mem_bot, ← h]
    exact ⟨g, rfl⟩
  rw [← hk, index_ker, eq_of_prime_order hd hc he, hc]

/-- The normalizer of any nonnormal line in a normal plane is precisely
the centralizer of the plane. -/
theorem normalizer_line_eq_centralizer (e : N ≃* Plane p) (L : PlaneLine N p)
    (hl : normalizer (L.val : Set G) ≠ ⊤) :
    normalizer (L.val : Set G) = centralizer (N : Set G) ∧
      (centralizer (N : Set G)).index = p := by
  have hN := (Nat.card_congr e.toEquiv).trans (card_plane p)
  have hL : ¬ L.val ≤ center G := fun h => hl (central_implies_normalizer h)
  have hn : ¬ N ≤ center G := fun h => hL (L.property.1.trans h)
  have hi : L.val ⊓ center G = ⊥ := by
    by_contra hs
    exact hL (inf_eq_left.mp (eq_of_prime_order inf_le_left L.property.2 hs))
  obtain ⟨x, hx, hx'⟩ := IsConcreteLE.not_le_iff_exists.mp hL
  have hxn := L.property.1 hx
  refine ⟨le_antisymm ?_ ((centralizer_le L.property.1).trans (centralizer_le_normalizer _)),
    index_centralizer_plane hN hn⟩
  intro g hg
  have h : g * x * g⁻¹ * x⁻¹ ∈ L.val ⊓ center G :=
    ⟨L.val.mul_mem ((mem_normalizer_iff.mp hg x).mp hx) (L.val.inv_mem hx),
      plane_commutator_central hN hn hxn g⟩
  rw [hi, mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact (centralizer_test hN (central_image hN hn).1 hxn hx' g).mpr h

end TopComb.BorelSmith
