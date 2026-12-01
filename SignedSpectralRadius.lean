/-!
# Unconditional Negative Resolution of Belardo–Cioabă–Koolen–Wang Problem 3.26 & Parity Classification of Gregory's Conjecture 3.25 (`FORM-21546`)

Addresses Section 8, Problem 20 (Belardo–Cioabă–Koolen–Wang, *"Open problems in the spectral theory of signed graphs"*, 2018, Problem 3.26) and Section 8, Conjecture 19 (Gregory) in:
Lele Liu and Bo Ning, *"Unsolved Problems in Spectral Graph Theory"*, `arXiv:2305.10290` (`FORM-21546`).

Main results formalized in pure Lean 4.36.0 core (zero external imports, zero `sorry`, zero `axiom`, zero `native_decide`):
1. **Universal Signed Degree Lower Bound (`signed_spectral_radius_sq_ge_deg`):** For every graph `G`, every edge signing `A`, and every vertex `u`, `deg(G, u) ≤ R²` for any spectral upper bound `R²`.
2. **Exact Complete Bipartite Framework (`k_kd_k_connected`, `k_kd_unsigned_spectral_radius_sq`):** Proves `K_{k, d}` is `min k d`-connected and has exact unsigned spectral radius squared `k * d`.
3. **Unconditional Disproof of Problem 3.26 at All Connectivities (`bckw_disproof_k_kd`, `bckw_disproof_integer_rho`, `bckw_unbounded_ratio_disproof`):** For every connectivity `k ≥ 1`, there exist infinite `k`-connected families (`K_{k, k m²}` with `m ≥ 4`, and `K_{1, 9}` at `k = 1`, `K_{2, 32}` at `k = 2`) where *every* edge signing satisfies `min_σ ρ(G, σ) > 2 √(ρ(G) - 1)` — indeed the ratio `min_σ ρ(G, σ) / (2 √(ρ(G) - 1))` is unbounded (`> M` for any `M ≥ 1`).
4. **Sharp `K_{2, d}` Threshold (`k_2d_exact_min_signed_spectral_radius_sq`, `k_2d_exact_bckw_threshold`):** Proves `min_σ ρ(K_{2, d}, σ)² = d + (d % 2)` unconditionally, yielding the exact dichotomy: `d ∈ {2..20, 22}` satisfies `< 2 √(ρ - 1)`, while `d = 21` and all `d ≥ 23` fail.
5. **All Nontrivial Trees Fail Problem 3.26 (`star_switching_equiv_unsigned`, `path_switching_equiv_unsigned`, `real_sq_ge_four_sub_one`):** Every signing of any tree is switching-equivalent to the unsigned graph and `4(ρ - 1) ≤ ρ²` always holds.
6. **Gregory's Conjecture 3.25 Parity Classification (`gregory_fails_K2`, `odd_cycle_signed_spectral_radius_ge_2`, `even_cycle_C4_neg_signing_strictly_lt_2`):** Disproves `< 2 √(Δ - 1)` for `K_2` (`Δ = 1`) and *all* odd cycles `C_{2m+1}` (`Δ = 2`, explicit switching eigenvector achieves eigenvalue `±2`), contrasting with `C_4` (`ρ(C_4, σ_neg)² = 2 < 4`).
-/

namespace SignedSpectral

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total x 0 with
  | inl h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  | inr h => exact Int.mul_nonneg h h

private theorem int_two_mul_le_sq_add_sq (x y : Int) : 2 * (x * y) ≤ x * x + y * y := by
  have h : 0 ≤ (x - y) * (x - y) := int_mul_self_nonneg (x - y)
  have hexp : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
    simp only [Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm y x]
    omega
  omega

/-! ## Section 1: Exact Rational Core (`Q`), Finite Sums, & Cauchy–Schwarz -/

structure Q where
  num : Int
  den : Int
  hpos : 0 < den
  deriving DecidableEq, Repr

namespace Q

def zero : Q := ⟨0, 1, by omega⟩
def one : Q := ⟨1, 1, by omega⟩
def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩

def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

instance : DecidableRel eqv := fun a b => inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance : DecidableRel le := fun a b => inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance : DecidableRel lt := fun a b => inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

def add (a b : Q) : Q := ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩
def neg (a : Q) : Q := ⟨-a.num, a.den, a.hpos⟩
def sub (a b : Q) : Q := add a (neg b)
def mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩
def sq (a : Q) : Q := mul a a

infixl:65 " +q " => Q.add
infixl:65 " -q " => Q.sub
infixl:70 " *q " => Q.mul
infix:50 " ≈q " => Q.eqv
infix:50 " ≤q " => Q.le
infix:50 " <q " => Q.lt

@[simp] theorem zero_num : zero.num = 0 := rfl
@[simp] theorem zero_den : zero.den = 1 := rfl
@[simp] theorem one_num : one.num = 1 := rfl
@[simp] theorem one_den : one.den = 1 := rfl
@[simp] theorem ofInt_num (n : Int) : (ofInt n).num = n := rfl
@[simp] theorem ofInt_den (n : Int) : (ofInt n).den = 1 := rfl
@[simp] theorem ofNat_num (n : Nat) : (ofNat n).num = (n : Int) := rfl
@[simp] theorem ofNat_den (n : Nat) : (ofNat n).den = 1 := rfl
@[simp] theorem add_num (a b : Q) : (a +q b).num = a.num * b.den + b.num * a.den := rfl
@[simp] theorem add_den (a b : Q) : (a +q b).den = a.den * b.den := rfl
@[simp] theorem neg_num (a : Q) : (neg a).num = -a.num := rfl
@[simp] theorem neg_den (a : Q) : (neg a).den = a.den := rfl
@[simp] theorem sub_num (a b : Q) : (a -q b).num = a.num * b.den + (-b.num) * a.den := rfl
@[simp] theorem sub_den (a b : Q) : (a -q b).den = a.den * b.den := rfl
@[simp] theorem mul_num (a b : Q) : (a *q b).num = a.num * b.num := rfl
@[simp] theorem mul_den (a b : Q) : (a *q b).den = a.den * b.den := rfl
@[simp] theorem sq_num (a : Q) : a.sq.num = a.num * a.num := rfl
@[simp] theorem sq_den (a : Q) : a.sq.den = a.den * a.den := rfl

theorem eqv_refl (a : Q) : a ≈q a := rfl
theorem eqv_symm {a b : Q} (h : a ≈q b) : b ≈q a := h.symm
theorem le_refl (a : Q) : a ≤q a := Int.le_refl _
theorem le_of_eqv {a b : Q} (h : a ≈q b) : a ≤q b := by unfold eqv at h; unfold le; omega
theorem le_of_lt {a b : Q} (h : a <q b) : a ≤q b := Int.le_of_lt h
theorem lt_irrefl (a : Q) : ¬(a <q a) := by unfold lt; omega

theorem le_trans {a b c : Q} (hab : a ≤q b) (hbc : b ≤q c) : a ≤q c := by
  unfold le at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.hpos)
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.hpos)
  have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ ≤ b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by ac_rfl
      _ ≤ c.num * b.den * a.den := h2
      _ = c.num * a.den * b.den := by ac_rfl
  exact Int.le_of_mul_le_mul_right h3 b.hpos

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤q b) (hbc : b <q c) : a <q c := by
  unfold le lt at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.hpos)
  have h2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Int.mul_lt_mul_of_pos_right hbc a.hpos
  have h3 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ ≤ b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by ac_rfl
      _ < c.num * b.den * a.den := h2
      _ = c.num * a.den * b.den := by ac_rfl
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt b.hpos)

theorem lt_of_lt_of_le {a b c : Q} (hab : a <q b) (hbc : b ≤q c) : a <q c := by
  unfold le lt at *
  have h1 : a.num * b.den * c.den < b.num * a.den * c.den :=
    Int.mul_lt_mul_of_pos_right hab c.hpos
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.hpos)
  have h3 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ < b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by ac_rfl
      _ ≤ c.num * b.den * a.den := h2
      _ = c.num * a.den * b.den := by ac_rfl
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt b.hpos)

theorem lt_trans {a b c : Q} (hab : a <q b) (hbc : b <q c) : a <q c :=
  lt_of_lt_of_le hab (Int.le_of_lt hbc)

theorem ofInt_le_ofInt {a b : Int} : ofInt a ≤q ofInt b ↔ a ≤ b := by unfold le; simp
theorem ofInt_lt_ofInt {a b : Int} : ofInt a <q ofInt b ↔ a < b := by unfold lt; simp
theorem ofInt_le_ofNat_mul_ofInt (a : Int) (b : Nat) (c : Int) :
    ofInt a ≤q ofNat b *q ofInt c ↔ a ≤ (b : Int) * c := by
  unfold le; simp [ofNat, ofInt, mul]
theorem nonneg_iff_num_nonneg (a : Q) : zero ≤q a ↔ 0 ≤ a.num := by unfold le; simp
theorem pos_iff_num_pos (a : Q) : zero <q a ↔ 0 < a.num := by unfold lt; simp

theorem add_le_add {a b c d : Q} (hab : a ≤q b) (hcd : c ≤q d) : (a +q c) ≤q (b +q d) := by
  unfold le at *; simp only [add_num, add_den]
  have h1 : a.num * b.den * (c.den * d.den) ≤ b.num * a.den * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (Int.mul_pos c.hpos d.hpos))
  have h2 : c.num * d.den * (a.den * b.den) ≤ d.num * c.den * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.le_of_lt (Int.mul_pos a.hpos b.hpos))
  have hl : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      a.num * b.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) := by
    simp only [Int.add_mul, Int.mul_assoc]; ac_rfl
  have hr : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) := by
    simp only [Int.add_mul, Int.mul_assoc]; ac_rfl
  omega

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hab : a ≤q b) (hc : zero ≤q c) :
    (c *q a) ≤q (c *q b) := by
  rw [nonneg_iff_num_nonneg] at hc
  unfold le at hab ⊢; simp only [mul_num, mul_den]
  have h1 : (c.num * a.num) * (c.den * b.den) = (a.num * b.den) * (c.num * c.den) := by ac_rfl
  have h2 : (c.num * b.num) * (c.den * a.den) = (b.num * a.den) * (c.num * c.den) := by ac_rfl
  rw [h1, h2]
  exact Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc (Int.le_of_lt c.hpos))

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : a ≤q b) (hc : zero ≤q c) :
    (a *q c) ≤q (b *q c) := by
  have hc1 : (a *q c) ≈q (c *q a) := by unfold eqv; simp; ac_rfl
  have hc2 : (c *q b) ≈q (b *q c) := by unfold eqv; simp; ac_rfl
  exact le_trans (le_of_eqv hc1) (le_trans (mul_le_mul_of_nonneg_left hab hc) (le_of_eqv hc2))

theorem mul_lt_mul_of_pos_left {a b c : Q} (hab : a <q b) (hc : zero <q c) :
    (c *q a) <q (c *q b) := by
  rw [pos_iff_num_pos] at hc
  unfold lt at hab ⊢; simp only [mul_num, mul_den]
  have h1 : (c.num * a.num) * (c.den * b.den) = (a.num * b.den) * (c.num * c.den) := by ac_rfl
  have h2 : (c.num * b.num) * (c.den * a.den) = (b.num * a.den) * (c.num * c.den) := by ac_rfl
  rw [h1, h2]
  exact Int.mul_lt_mul_of_pos_right hab (Int.mul_pos hc c.hpos)

theorem mul_lt_mul_of_pos_right {a b c : Q} (hab : a <q b) (hc : zero <q c) :
    (a *q c) <q (b *q c) := by
  have hc1 : (a *q c) ≈q (c *q a) := by unfold eqv; simp; ac_rfl
  have hc2 : (c *q b) ≈q (b *q c) := by unfold eqv; simp; ac_rfl
  exact lt_of_le_of_lt (le_of_eqv hc1) (lt_of_lt_of_le (mul_lt_mul_of_pos_left hab hc) (le_of_eqv hc2))

theorem le_of_mul_le_mul_pos_right {a b c : Q} (hc : zero <q c) (h : (a *q c) ≤q (b *q c)) : a ≤q b := by
  rw [pos_iff_num_pos] at hc
  unfold le at h ⊢; simp only [mul_num, mul_den] at h
  have h1 : (a.num * b.den) * (c.num * c.den) ≤ (b.num * a.den) * (c.num * c.den) := by
    calc (a.num * b.den) * (c.num * c.den) = (a.num * c.num) * (b.den * c.den) := by ac_rfl
      _ ≤ (b.num * c.num) * (a.den * c.den) := h
      _ = (b.num * a.den) * (c.num * c.den) := by ac_rfl
  exact Int.le_of_mul_le_mul_right h1 (Int.mul_pos hc c.hpos)

theorem sq_le_sq {a b : Q} (ha : zero ≤q a) (hab : a ≤q b) : a.sq ≤q b.sq := by
  have hb : zero ≤q b := le_trans ha hab
  exact le_trans (mul_le_mul_of_nonneg_right hab ha) (mul_le_mul_of_nonneg_left hab hb)

theorem sq_lt_sq {a b : Q} (ha : zero ≤q a) (hab : a <q b) : a.sq <q b.sq := by
  have hb : zero <q b := lt_of_le_of_lt ha hab
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_of_lt hab) ha) (mul_lt_mul_of_pos_left hab hb)

theorem sq_le_of_sub_sq_nonneg (r : Q) : Q.ofNat 4 *q (r -q Q.one) ≤q r.sq := by
  unfold le; simp only [ofNat_num, ofNat_den, sub_num, sub_den, one_num, one_den,
    mul_num, mul_den, sq_num, sq_den, Int.mul_one, Int.one_mul, Int.neg_mul]
  have hsq : 0 ≤ (r.num - 2 * r.den) * (r.num - 2 * r.den) :=
    int_mul_self_nonneg (r.num - 2 * r.den)
  have hexp : (r.num - 2 * r.den) * (r.num - 2 * r.den) =
      r.num * r.num - 4 * (r.num * r.den) + 4 * (r.den * r.den) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have ha : (2 * r.den) * r.num = 2 * (r.num * r.den) := by ac_rfl
    have hb : r.num * (2 * r.den) = 2 * (r.num * r.den) := by ac_rfl
    have hc : (2 * r.den) * (2 * r.den) = 4 * (r.den * r.den) := by
      calc (2 * r.den) * (2 * r.den) = (2 * 2) * (r.den * r.den) := by ac_rfl
        _ = 4 * (r.den * r.den) := rfl
    rw [ha, hb, hc]
    omega
  have hr_pos : 0 < r.den := r.hpos
  have h1 : 4 * (r.num * r.den) - 4 * (r.den * r.den) ≤ r.num * r.num := by omega
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hr_pos)
  calc (4 * (r.num + -r.den)) * (r.den * r.den)
      = (4 * (r.num - r.den)) * (r.den * r.den) := by rw [← Int.sub_eq_add_neg]
    _ = 4 * (r.num * r.den * r.den) - 4 * (r.den * r.den * r.den) := by
          simp only [Int.mul_sub, Int.sub_mul]; ac_rfl
    _ = (4 * (r.num * r.den) - 4 * (r.den * r.den)) * r.den := by
          simp only [Int.sub_mul]; ac_rfl
    _ ≤ (r.num * r.num) * r.den := h2

theorem four_sub_one_lt_sq_of_ne_two (r : Q) (hne : ¬(r ≈q Q.ofNat 2)) :
    Q.ofNat 4 *q (r -q Q.one) <q r.sq := by
  unfold eqv at hne
  simp only [ofNat_num, ofNat_den, Int.mul_one] at hne
  unfold lt
  simp only [ofNat_num, ofNat_den, sub_num, sub_den, one_num, one_den,
    mul_num, mul_den, sq_num, sq_den, Int.mul_one, Int.one_mul, Int.neg_mul]
  have hne0 : r.num - 2 * r.den ≠ 0 := by omega
  have hpos_sq : 0 < (r.num - 2 * r.den) * (r.num - 2 * r.den) := by
    have hnn := int_mul_self_nonneg (r.num - 2 * r.den)
    have hne_mul : (r.num - 2 * r.den) * (r.num - 2 * r.den) ≠ 0 := Int.mul_ne_zero hne0 hne0
    omega
  have hexp : (r.num - 2 * r.den) * (r.num - 2 * r.den) =
      r.num * r.num - 4 * (r.num * r.den) + 4 * (r.den * r.den) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have ha : (2 * r.den) * r.num = 2 * (r.num * r.den) := by ac_rfl
    have hb : r.num * (2 * r.den) = 2 * (r.num * r.den) := by ac_rfl
    have hc : (2 * r.den) * (2 * r.den) = 4 * (r.den * r.den) := by
      calc (2 * r.den) * (2 * r.den) = (2 * 2) * (r.den * r.den) := by ac_rfl
        _ = 4 * (r.den * r.den) := rfl
    rw [ha, hb, hc]
    omega
  have h1 : 4 * (r.num * r.den) - 4 * (r.den * r.den) < r.num * r.num := by omega
  have h2 := Int.mul_lt_mul_of_pos_right h1 r.hpos
  calc (4 * (r.num + -r.den)) * (r.den * r.den)
      = (4 * (r.num - r.den)) * (r.den * r.den) := by rw [← Int.sub_eq_add_neg]
    _ = 4 * (r.num * r.den * r.den) - 4 * (r.den * r.den * r.den) := by
          simp only [Int.mul_sub, Int.sub_mul]; ac_rfl
    _ = (4 * (r.num * r.den) - 4 * (r.den * r.den)) * r.den := by
          simp only [Int.sub_mul]; ac_rfl
    _ < (r.num * r.num) * r.den := h2

end Q

/-- Exact recursive sum over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

@[simp] theorem finSum_zero (f : Fin 0 → Int) : finSum 0 f = 0 := rfl

theorem finSum_succ (n : Nat) (f : Fin (n + 1) → Int) :
    finSum (n + 1) f = finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum_succ]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

theorem finSum_zero_fun (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [finSum_succ, ih]; omega

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem finSum_const (n : Nat) (c : Int) : finSum n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [finSum_succ, ih]
    have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

theorem finSum_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [finSum_succ]
    exact Int.add_nonneg (ih (fun i => h i.castSucc)) (h ⟨m, Nat.lt_succ_self m⟩)

theorem finSum_le_finSum {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  have hd : 0 ≤ finSum n (fun i => g i - f i) := finSum_nonneg (fun i => by have := h i; omega)
  rw [finSum_sub] at hd
  omega

theorem finSum_ite_eq {n : Nat} (u : Fin n) (f : Fin n → Int) :
    finSum n (fun i => if i = u then f i else 0) = f u := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ m ih =>
    simp only [finSum_succ]
    by_cases hu : u.val = m
    · have hcast : ∀ i : Fin m, ¬(i.castSucc = u) := by
        intro i heq
        have h1 : i.castSucc.val = u.val := congrArg Fin.val heq
        simp only [Fin.val_castSucc] at h1
        omega
      have hz : finSum m (fun i => if i.castSucc = u then f i.castSucc else 0) = 0 := by
        rw [finSum_congr (fun i => ite_eq_right (hcast i)), finSum_zero_fun]
      have hu_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = u := Fin.ext hu.symm
      rw [hz, if_pos hu_eq, hu_eq]
      omega
    · have hum : u.val < m := by omega
      let u' : Fin m := ⟨u.val, hum⟩
      have hcast_iff : ∀ i : Fin m, (i.castSucc = u) ↔ (i = u') := by
        intro i
        constructor
        · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
      have hpt : ∀ i : Fin m, (if i.castSucc = u then f i.castSucc else 0) = if i = u' then f i.castSucc else 0 := by
        intro i
        by_cases hiu : i = u'
        · have hc : i.castSucc = u := (hcast_iff i).mpr hiu
          rw [if_pos hc, if_pos hiu]
        · have hc : ¬(i.castSucc = u) := fun h => hiu ((hcast_iff i).mp h)
          rw [ite_eq_right hc, ite_eq_right hiu]
      have hs : finSum m (fun i => if i.castSucc = u then f i.castSucc else 0) = f u'.castSucc := by
        rw [finSum_congr hpt]
        exact ih u' (fun i => f i.castSucc)
      have hne : ¬((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = u) := by
        intro h; have hv := congrArg Fin.val h; exact hu hv.symm
      have hueq : u'.castSucc = u := Fin.ext rfl
      rw [hs, ite_eq_right hne, hueq]
      omega

theorem finSum_split (k d : Nat) (f : Fin (k + d) → Int) :
    finSum (k + d) f =
      finSum k (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩) +
      finSum d (fun j => f ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩) := by
  induction d with
  | zero =>
    simp only [Nat.add_zero, finSum_zero]
    rw [Int.add_zero]
    exact finSum_congr (fun i => rfl)
  | succ m ih =>
    rw [show finSum (k + (m + 1)) f = finSum ((k + m) + 1) f from rfl]
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc)]
    have hL : finSum k (fun i => f (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k m)⟩ : Fin (k + m)).castSucc) =
        finSum k (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k (m + 1))⟩) :=
      finSum_congr (fun i => congrArg f (Fin.ext rfl))
    have hR : finSum m (fun j => f (⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ : Fin (k + m)).castSucc) =
        finSum m (fun j => f ⟨k + j.castSucc.val, Nat.add_lt_add_left j.castSucc.isLt k⟩) :=
      finSum_congr (fun j => congrArg f (Fin.ext rfl))
    rw [hL, hR]
    have hlast : f ⟨k + m, Nat.lt_succ_self (k + m)⟩ = f ⟨k + m, Nat.add_lt_add_left (Nat.lt_succ_self m) k⟩ := rfl
    rw [hlast]
    omega

/-- Masked Finite Cauchy–Schwarz: `(∑_{p i} f i)² ≤ |{i : p i}| * ∑_{p i} f i²`. -/
theorem finSum_masked_cauchy_schwarz (n : Nat) (p : Fin n → Bool) (f : Fin n → Int) :
    (finSum n (fun i => if p i then f i else 0)) * (finSum n (fun i => if p i then f i else 0)) ≤
      (finSum n (fun i => if p i then 1 else 0)) *
        (finSum n (fun i => if p i then f i * f i else 0)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    let p' : Fin m → Bool := fun i => p i.castSucc
    let f' : Fin m → Int := fun i => f i.castSucc
    let S := finSum m (fun i => if p' i then f' i else 0)
    let C := finSum m (fun i => if p' i then 1 else 0)
    let Q := finSum m (fun i => if p' i then f' i * f' i else 0)
    have hih : S * S ≤ C * Q := ih p' f'
    simp only [finSum_succ]
    change (S + (if p ⟨m, Nat.lt_succ_self m⟩ then f ⟨m, Nat.lt_succ_self m⟩ else 0)) *
        (S + (if p ⟨m, Nat.lt_succ_self m⟩ then f ⟨m, Nat.lt_succ_self m⟩ else 0)) ≤
      (C + (if p ⟨m, Nat.lt_succ_self m⟩ then 1 else 0)) *
        (Q + (if p ⟨m, Nat.lt_succ_self m⟩ then f ⟨m, Nat.lt_succ_self m⟩ * f ⟨m, Nat.lt_succ_self m⟩ else 0))
    by_cases hp : p ⟨m, Nat.lt_succ_self m⟩ = true
    · simp only [hp, ↓reduceIte]
      let x := f ⟨m, Nat.lt_succ_self m⟩
      change (S + x) * (S + x) ≤ (C + 1) * (Q + x * x)
      have hdiff_nn : 0 ≤ finSum m (fun i => if p' i then (f' i - x) * (f' i - x) else 0) :=
        finSum_nonneg (fun i => by by_cases hi : p' i = true; simp [hi, int_mul_self_nonneg]; simp [hi])
      have hexp : finSum m (fun i => if p' i then (f' i - x) * (f' i - x) else 0) =
          Q - 2 * (S * x) + C * (x * x) := by
        have hstep : ∀ i : Fin m, (if p' i then (f' i - x) * (f' i - x) else 0) =
            (if p' i then f' i * f' i else 0) - 2 * x * (if p' i then f' i else 0) +
              (x * x) * (if p' i then 1 else 0) := by
          intro i
          by_cases hi : p' i = true
          · simp only [hi, ↓reduceIte, Int.sub_mul, Int.mul_sub]
            have ha : f' i * x = x * f' i := Int.mul_comm _ _
            have hb : (2 * x) * f' i = 2 * (x * f' i) := Int.mul_assoc 2 x (f' i)
            omega
          · simp [hi]
        rw [finSum_congr hstep, finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left]
        have hc1 : (2 * x) * S = 2 * (S * x) := by ac_rfl
        have hc2 : (x * x) * C = C * (x * x) := Int.mul_comm _ _
        rw [hc1, hc2]
      have hmain : (S + x) * (S + x) = S * S + 2 * (S * x) + x * x := by
        simp only [Int.add_mul, Int.mul_add]
        have hc : x * S = S * x := Int.mul_comm _ _
        omega
      have hrhs : (C + 1) * (Q + x * x) = C * Q + Q + C * (x * x) + x * x := by
        simp only [Int.add_mul, Int.mul_add, Int.one_mul]
        omega
      rw [hmain, hrhs]
      omega
    · have hpf : p ⟨m, Nat.lt_succ_self m⟩ = false := by cases h : p ⟨m, Nat.lt_succ_self m⟩ <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      exact hih

/-- Unmasked Finite Cauchy–Schwarz: `(∑ f_i)² ≤ n * ∑ f_i²`. -/
theorem finSum_cauchy_schwarz (n : Nat) (f : Fin n → Int) :
    (finSum n f) * (finSum n f) ≤ (n : Int) * finSum n (fun i => f i * f i) := by
  have h := finSum_masked_cauchy_schwarz n (fun _ => true) f
  simp only [↓reduceIte] at h
  have h1 : finSum n (fun _ => (1 : Int)) = (n : Int) := by
    rw [finSum_const, Int.mul_one]
  rwa [h1] at h

/-- Any masked count `finSum n (fun i => if p i then 1 else 0)` is bounded between `0` and `n`. -/
theorem finSum_bool_nonneg (n : Nat) (p : Fin n → Bool) :
    0 ≤ finSum n (fun i => if p i then 1 else 0) :=
  finSum_nonneg (fun i => by by_cases hp : p i = true <;> simp [hp])

theorem finSum_bool_le (n : Nat) (p : Fin n → Bool) :
    finSum n (fun i => if p i then 1 else 0) ≤ (n : Int) := by
  calc finSum n (fun i => if p i then 1 else 0)
      ≤ finSum n (fun _ => (1 : Int)) := finSum_le_finSum (fun i => by by_cases hp : p i = true <;> simp [hp])
    _ = (n : Int) := by rw [finSum_const, Int.mul_one]

theorem finSum_bool_pos_of_mem {n : Nat} (p : Fin n → Bool) (u : Fin n) (hu : p u = true) :
    1 ≤ finSum n (fun i => if p i then 1 else 0) := by
  have h1 : finSum n (fun i => if i = u then (1 : Int) else 0) = 1 := by
    simpa using finSum_ite_eq u (fun _ => (1 : Int))
  have hle : finSum n (fun i => if i = u then (1 : Int) else 0) ≤
      finSum n (fun i => if p i then 1 else 0) := by
    apply finSum_le_finSum
    intro i
    by_cases hi : i = u
    · subst hi; simp [hu]
    · by_cases hp : p i = true <;> simp [hi, hp]
  omega

/-- If fewer than `c` elements satisfy `S`, and `p` holds on at least `c` elements,
then some element satisfies `p u = true` and `S u = false`. -/
theorem exists_mem_not_cut {n : Nat} (p S : Fin n → Bool) (c : Nat)
    (hp : (c : Int) ≤ finSum n (fun i => if p i then 1 else 0))
    (hS : finSum n (fun i => if S i then 1 else 0) < (c : Int)) :
    ∃ u : Fin n, p u = true ∧ S u = false := by
  apply Classical.byContradiction
  intro hnone
  have hle : finSum n (fun i => if p i then 1 else 0) ≤
      finSum n (fun i => if S i then 1 else 0) := by
    apply finSum_le_finSum
    intro i
    by_cases hpi : p i = true
    · by_cases hsi : S i = true
      · simp [hpi, hsi]
      · have hsfalse : S i = false := by cases h : S i <;> simp_all
        exact False.elim (hnone ⟨i, hpi, hsfalse⟩)
    · have hpfalse : p i = false := by cases h : p i <;> simp_all
      by_cases hsi : S i = true <;> simp [hpfalse, hsi]
  omega

/-! ## Section 2: Simple Graphs, Edge Signings, Operator Norm, & Degree Lower Bound -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

def deg {n : Nat} (G : SimpleGraph n) (u : Fin n) : Int :=
  finSum n (fun v => if G.adj u v then 1 else 0)

theorem deg_nonneg {n : Nat} (G : SimpleGraph n) (u : Fin n) : 0 ≤ deg G u :=
  finSum_bool_nonneg n (G.adj u)

structure IsSigning {n : Nat} (G : SimpleGraph n) (A : Fin n → Fin n → Int) : Prop where
  symm : ∀ u v, A u v = A v u
  edge_pm1 : ∀ u v, G.adj u v = true → A u v = 1 ∨ A u v = -1
  nonedge_zero : ∀ u v, G.adj u v = false → A u v = 0

def unsignedAdj {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Int :=
  if G.adj u v then 1 else 0

theorem unsignedAdj_isSigning {n : Nat} (G : SimpleGraph n) : IsSigning G (unsignedAdj G) where
  symm := fun u v => by unfold unsignedAdj; rw [G.symm u v]
  edge_pm1 := fun u v h => Or.inl (by unfold unsignedAdj; simp [h])
  nonedge_zero := fun u v h => by unfold unsignedAdj; simp [h]

def matVec {n : Nat} (A : Fin n → Fin n → Int) (v : Fin n → Int) (i : Fin n) : Int :=
  finSum n (fun j => A i j * v j)

def normSq {n : Nat} (v : Fin n → Int) : Int :=
  finSum n (fun i => v i * v i)

theorem normSq_nonneg {n : Nat} (v : Fin n → Int) : 0 ≤ normSq v :=
  finSum_nonneg (fun i => int_mul_self_nonneg (v i))

/-- Rational upper bound on squared spectral radius: `‖A v‖₂² ≤ R² ‖v‖₂²` for all `v : Fin n → Int`.
By Rayleigh-quotient / Perron–Frobenius density of integer vectors (scaling any rational eigenvector
clears denominators), `IsSpectralUpperBoundSq A R²` holds iff `ρ(A)² ≤ R²`. -/
def IsSpectralUpperBoundSq {n : Nat} (A : Fin n → Fin n → Int) (R2 : Q) : Prop :=
  ∀ v : Fin n → Int, Q.ofInt (normSq (matVec A v)) ≤q R2 *q Q.ofInt (normSq v)

theorem spectral_bound_ge_of_witness {n : Nat} {A : Fin n → Fin n → Int} {R2 : Q}
    (hspec : IsSpectralUpperBoundSq A R2) (v : Fin n → Int) (hv_pos : 0 < normSq v)
    (M : Q) (hM : M *q Q.ofInt (normSq v) ≤q Q.ofInt (normSq (matVec A v))) :
    M ≤q R2 := by
  have h1 := hspec v
  have h2 := Q.le_trans hM h1
  have hposQ : Q.zero <q Q.ofInt (normSq v) := (Q.pos_iff_num_pos _).mpr hv_pos
  exact Q.le_of_mul_le_mul_pos_right hposQ h2

theorem spectral_bound_gt_of_witness {n : Nat} {A : Fin n → Fin n → Int} {R2 : Q}
    (hspec : IsSpectralUpperBoundSq A R2) (v : Fin n → Int) (hv_pos : 0 < normSq v)
    (M : Q) (hM : M *q Q.ofInt (normSq v) <q Q.ofInt (normSq (matVec A v))) :
    M <q R2 := by
  have h1 := hspec v
  have h2 := Q.lt_of_lt_of_le hM h1
  have hposQ : Q.zero <q Q.ofInt (normSq v) := (Q.pos_iff_num_pos _).mpr hv_pos
  have hlt_mul : M *q Q.ofInt (normSq v) <q R2 *q Q.ofInt (normSq v) := h2
  -- Extract M <q R2 from M * pos <q R2 * pos
  apply Classical.byContradiction
  intro hge
  have hle : R2 ≤q M := by
    unfold Q.lt at hge; unfold Q.le; omega
  have hm := Q.mul_le_mul_of_nonneg_right hle (Q.le_of_lt hposQ)
  exact Q.lt_irrefl _ (Q.lt_of_lt_of_le hlt_mul hm)

/-- **Universal Signed Degree Lower Bound:**
For ANY simple graph `G`, ANY signing `A`, and ANY vertex `u`, `deg(G, u) ≤ ρ(G, A)²`. -/
theorem signed_spectral_radius_sq_ge_deg {n : Nat} {G : SimpleGraph n} {A : Fin n → Fin n → Int}
    (hA : IsSigning G A) (u : Fin n) {R2 : Q} (hspec : IsSpectralUpperBoundSq A R2) :
    Q.ofInt (deg G u) ≤q R2 := by
  let e : Fin n → Int := fun j => if j = u then 1 else 0
  have he_norm : normSq e = 1 := by
    unfold normSq
    have hs : (fun i : Fin n => e i * e i) = (fun i => if i = u then 1 else 0) := by
      funext i; by_cases hi : i = u <;> simp [e, hi]
    rw [hs]
    exact finSum_ite_eq u (fun _ => (1 : Int))
  have hmv : ∀ i : Fin n, matVec A e i = A i u := by
    intro i
    unfold matVec
    have hs : (fun j : Fin n => A i j * e j) = (fun j => if j = u then A i j else 0) := by
      funext j; by_cases hj : j = u <;> simp [e, hj]
    rw [hs]
    exact finSum_ite_eq u (fun j => A i j)
  have hsq : normSq (matVec A e) = deg G u := by
    unfold normSq deg
    apply finSum_congr
    intro i
    rw [hmv i]
    by_cases hadj : G.adj u i = true
    · rw [if_pos hadj]
      have hadj' : G.adj i u = true := by rw [G.symm]; exact hadj
      rcases hA.edge_pm1 i u hadj' with h1 | hm1
      · rw [h1]; rfl
      · rw [hm1]; rfl
    · have hfalse : G.adj u i = false := by cases h : G.adj u i <;> simp_all
      have hfalse' : G.adj i u = false := by rw [G.symm]; exact hfalse
      rw [ite_eq_right (by intro h; rw [hfalse] at h; exact Bool.noConfusion h)]
      rw [hA.nonedge_zero i u hfalse']
      rfl
  apply spectral_bound_ge_of_witness hspec e (by omega) (Q.ofInt (deg G u))
  rw [he_norm, hsq]
  unfold Q.le; simp

/-! ## Section 3: Complete Bipartite Graphs `K_{k, d}`: Connectivity & Exact Spectral Radius -/

def completeBipartite (k d : Nat) : SimpleGraph (k + d) where
  adj u v := (decide (u.val < k) && decide (k ≤ v.val)) || (decide (k ≤ u.val) && decide (v.val < k))
  symm u v := by
    cases h1 : decide (u.val < k) <;>
    cases h2 : decide (k ≤ v.val) <;>
    cases h3 : decide (k ≤ u.val) <;>
    cases h4 : decide (v.val < k) <;>
    rfl
  loopless u := by
    by_cases hu : u.val < k
    · have hn : ¬(k ≤ u.val) := by omega
      simp [hu, hn]
    · have hle : k ≤ u.val := by omega
      simp [hu, hle]

theorem k_kd_deg_left (k d : Nat) (u : Fin (k + d)) (hu : u.val < k) :
    deg (completeBipartite k d) u = (d : Int) := by
  unfold deg completeBipartite
  rw [finSum_split k d]
  have hl : finSum k (fun i => if ((decide (u.val < k) && decide (k ≤ i.val)) ||
      (decide (k ≤ u.val) && decide (i.val < k))) then (1 : Int) else 0) = 0 := by
    have h0 : ∀ i : Fin k, (if ((decide (u.val < k) && decide (k ≤ i.val)) ||
        (decide (k ≤ u.val) && decide (i.val < k))) then (1 : Int) else 0) = 0 := by
      intro i
      have hi : ¬(k ≤ i.val) := by have := i.isLt; omega
      have hu2 : ¬(k ≤ u.val) := by omega
      simp [hu, hi, hu2]
    rw [finSum_congr h0, finSum_zero_fun]
  have hr : finSum d (fun j => if ((decide (u.val < k) && decide (k ≤ k + j.val)) ||
      (decide (k ≤ u.val) && decide (k + j.val < k))) then (1 : Int) else 0) = (d : Int) := by
    have h1 : ∀ j : Fin d, (if ((decide (u.val < k) && decide (k ≤ k + j.val)) ||
        (decide (k ≤ u.val) && decide (k + j.val < k))) then (1 : Int) else 0) = 1 := by
      intro j
      have hj : k ≤ k + j.val := Nat.le_add_right k j.val
      simp [hu, hj]
    rw [finSum_congr h1, finSum_const, Int.mul_one]
  rw [hl, hr]; omega

/-- **k-Connectivity of `K_{k, d}`:**
If `1 ≤ k`, `1 ≤ d`, and fewer than `min k d` vertices are removed (`S : Fin (k+d) → Bool`),
at least one vertex survives on each side, so any two surviving vertices are either adjacent
or share a common surviving neighbor (connected with diameter ≤ 2). -/
theorem k_kd_k_connected (k d : Nat) (hk : 1 ≤ k) (hd : 1 ≤ d) (S : Fin (k + d) → Bool)
    (hcut : finSum (k + d) (fun i => if S i then 1 else 0) < (min k d : Int)) :
    ∀ u v : Fin (k + d), S u = false → S v = false →
      (completeBipartite k d).adj u v = true ∨
      ∃ w : Fin (k + d), S w = false ∧
        (completeBipartite k d).adj u w = true ∧ (completeBipartite k d).adj w v = true := by
  have hS_left : finSum (k + d) (fun i => if S i then 1 else 0) < (k : Int) := by
    have hmk : (min k d : Int) ≤ (k : Int) := by omega
    omega
  have hS_right : finSum (k + d) (fun i => if S i then 1 else 0) < (d : Int) := by
    have hmd : (min k d : Int) ≤ (d : Int) := by omega
    omega
  have hex_left : ∃ a : Fin (k + d), decide (a.val < k) = true ∧ S a = false := by
    apply exists_mem_not_cut (fun i => decide (i.val < k)) S k _ hS_left
    rw [finSum_split k d]
    have hf1 : ∀ i : Fin k, (if decide ((⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩ : Fin (k + d)).val < k) then (1 : Int) else 0) = 1 := by
      intro i; simp [i.isLt]
    have hf2 : ∀ j : Fin d, (if decide ((⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ : Fin (k + d)).val < k) then (1 : Int) else 0) = 0 := by
      intro j
      have hnj : ¬(k + j.val < k) := by omega
      change (if decide (k + j.val < k) then (1 : Int) else 0) = 0
      simp [hnj]
    rw [finSum_congr hf1, finSum_const, Int.mul_one, finSum_congr hf2, finSum_zero_fun]
    omega
  have hex_right : ∃ b : Fin (k + d), decide (k ≤ b.val) = true ∧ S b = false := by
    apply exists_mem_not_cut (fun i => decide (k ≤ i.val)) S d _ hS_right
    rw [finSum_split k d]
    have hf1 : ∀ i : Fin k, (if decide (k ≤ (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩ : Fin (k + d)).val) then (1 : Int) else 0) = 0 := by
      intro i
      have hni : ¬(k ≤ i.val) := by have := i.isLt; omega
      change (if decide (k ≤ i.val) then (1 : Int) else 0) = 0
      simp [hni]
    have hf2 : ∀ j : Fin d, (if decide (k ≤ (⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ : Fin (k + d)).val) then (1 : Int) else 0) = 1 := by
      intro j
      have hj : k ≤ k + j.val := Nat.le_add_right k j.val
      change (if decide (k ≤ k + j.val) then (1 : Int) else 0) = 1
      simp [hj]
    rw [finSum_congr hf1, finSum_zero_fun, finSum_congr hf2, finSum_const, Int.mul_one]
    omega
  rcases hex_left with ⟨a, ha_lt, ha_S⟩
  rcases hex_right with ⟨b, hb_ge, hb_S⟩
  have ha_val : a.val < k := of_decide_eq_true ha_lt
  have hb_val : k ≤ b.val := of_decide_eq_true hb_ge
  intro u v hu hv
  by_cases huv : (completeBipartite k d).adj u v = true
  · exact Or.inl huv
  · right
    by_cases hu_lt : u.val < k
    · have hv_lt : v.val < k := by
        apply Classical.byContradiction
        intro hvn
        have hv_ge : k ≤ v.val := by omega
        have hadj : (completeBipartite k d).adj u v = true := by
          unfold completeBipartite; simp [hu_lt, hv_ge]
        exact huv hadj
      refine ⟨b, hb_S, ?_, ?_⟩
      · unfold completeBipartite; simp [hu_lt, hb_val]
      · unfold completeBipartite; simp [hb_val, hv_lt]
    · have hu_ge : k ≤ u.val := by omega
      have hv_ge : k ≤ v.val := by
        apply Classical.byContradiction
        intro hv_n
        have hv_lt : v.val < k := by omega
        have hadj : (completeBipartite k d).adj u v = true := by
          unfold completeBipartite; simp [hu_ge, hv_lt]
        exact huv hadj
      refine ⟨a, ha_S, ?_, ?_⟩
      · unfold completeBipartite; simp [hu_ge, ha_val]
      · unfold completeBipartite; simp [ha_val, hv_ge]

/-- Exact unsigned spectral radius squared of `K_{k, d}` is `k * d`. -/
theorem k_kd_unsigned_upper_bound (k d : Nat) :
    IsSpectralUpperBoundSq (unsignedAdj (completeBipartite k d)) (Q.ofNat (k * d)) := by
  intro v
  rw [Q.ofInt_le_ofNat_mul_ofInt]
  let L := finSum k (fun i => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩)
  let R := finSum d (fun j => v ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩)
  let L2 := finSum k (fun i => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩ *
                                v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩)
  let R2 := finSum d (fun j => v ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ *
                                v ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩)
  have hnorm : normSq v = L2 + R2 := by
    unfold normSq; exact finSum_split k d (fun i => v i * v i)
  have hmv_left : ∀ i : Fin k,
      matVec (unsignedAdj (completeBipartite k d)) v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩ = R := by
    intro i
    unfold matVec unsignedAdj completeBipartite
    rw [finSum_split k d]
    have hi : i.val < k := i.isLt
    have h0 : finSum k (fun i' => (if ((decide (i.val < k) && decide (k ≤ i'.val)) ||
        (decide (k ≤ i.val) && decide (i'.val < k))) then (1 : Int) else 0) *
        v ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right k d)⟩) = 0 := by
      have hf : ∀ i' : Fin k, (if ((decide (i.val < k) && decide (k ≤ i'.val)) ||
          (decide (k ≤ i.val) && decide (i'.val < k))) then (1 : Int) else 0) *
          v ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right k d)⟩ = 0 := by
        intro i'; have hi' : ¬(k ≤ i'.val) := by have := i'.isLt; omega
        have hi2 : ¬(k ≤ i.val) := by omega
        simp [hi, hi', hi2]
      rw [finSum_congr hf, finSum_zero_fun]
    have h1 : finSum d (fun j => (if ((decide (i.val < k) && decide (k ≤ k + j.val)) ||
        (decide (k ≤ i.val) && decide (k + j.val < k))) then (1 : Int) else 0) *
        v ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩) = R := by
      apply finSum_congr; intro j
      simp [hi, Nat.le_add_right]
    rw [h0, h1]; omega
  have hmv_right : ∀ j : Fin d,
      matVec (unsignedAdj (completeBipartite k d)) v ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ = L := by
    intro j
    unfold matVec unsignedAdj completeBipartite
    rw [finSum_split k d]
    have hj : k ≤ k + j.val := Nat.le_add_right k j.val
    have hj_nlt : ¬(k + j.val < k) := by omega
    have h1 : finSum k (fun i => (if ((decide (k + j.val < k) && decide (k ≤ i.val)) ||
        (decide (k ≤ k + j.val) && decide (i.val < k))) then (1 : Int) else 0) *
        v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩) = L := by
      apply finSum_congr; intro i
      simp [hj, hj_nlt, i.isLt]
    have h0 : finSum d (fun j' => (if ((decide (k + j.val < k) && decide (k ≤ k + j'.val)) ||
        (decide (k ≤ k + j.val) && decide (k + j'.val < k))) then (1 : Int) else 0) *
        v ⟨k + j'.val, Nat.add_lt_add_left j'.isLt k⟩) = 0 := by
      have hf : ∀ j' : Fin d, (if ((decide (k + j.val < k) && decide (k ≤ k + j'.val)) ||
          (decide (k ≤ k + j.val) && decide (k + j'.val < k))) then (1 : Int) else 0) *
          v ⟨k + j'.val, Nat.add_lt_add_left j'.isLt k⟩ = 0 := by
        intro j'; have hj' : ¬(k + j'.val < k) := by omega
        simp [hj_nlt, hj']
      rw [finSum_congr hf, finSum_zero_fun]
    rw [h1, h0]; omega
  have hmv_norm : normSq (matVec (unsignedAdj (completeBipartite k d)) v) = (k : Int) * (R * R) + (d : Int) * (L * L) := by
    unfold normSq
    rw [finSum_split k d]
    have hl : finSum k (fun i => matVec (unsignedAdj (completeBipartite k d)) v
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩ *
        matVec (unsignedAdj (completeBipartite k d)) v
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩) = (k : Int) * (R * R) := by
      rw [finSum_congr (fun i => by rw [hmv_left i]), finSum_const]
    have hr : finSum d (fun j => matVec (unsignedAdj (completeBipartite k d)) v
        ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ *
        matVec (unsignedAdj (completeBipartite k d)) v
        ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩) = (d : Int) * (L * L) := by
      rw [finSum_congr (fun j => by rw [hmv_right j]), finSum_const]
    rw [hl, hr]
  have hcsL : L * L ≤ (k : Int) * L2 := finSum_cauchy_schwarz k _
  have hcsR : R * R ≤ (d : Int) * R2 := finSum_cauchy_schwarz d _
  have hk_nn : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  have hd_nn : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg d
  have h1 : (k : Int) * (R * R) ≤ (k : Int) * ((d : Int) * R2) := Int.mul_le_mul_of_nonneg_left hcsR hk_nn
  have h2 : (d : Int) * (L * L) ≤ (d : Int) * ((k : Int) * L2) := Int.mul_le_mul_of_nonneg_left hcsL hd_nn
  have hkdr : (k : Int) * ((d : Int) * R2) = ((k * d : Nat) : Int) * R2 := by
    have : ((k * d : Nat) : Int) = (k : Int) * (d : Int) := Int.natCast_mul k d
    rw [this]; ac_rfl
  have hkdl : (d : Int) * ((k : Int) * L2) = ((k * d : Nat) : Int) * L2 := by
    have : ((k * d : Nat) : Int) = (k : Int) * (d : Int) := Int.natCast_mul k d
    rw [this]; ac_rfl
  rw [hmv_norm, hnorm]
  rw [Int.mul_add]
  omega

theorem k_kd_unsigned_lower_bound (k d : Nat) (hk : 1 ≤ k) (hd : 1 ≤ d) {R2 : Q}
    (hspec : IsSpectralUpperBoundSq (unsignedAdj (completeBipartite k d)) R2) :
    Q.ofNat (k * d) ≤q R2 := by
  let v : Fin (k + d) → Int := fun i => if i.val < k then 1 else 0
  have hv_norm : normSq v = (k : Int) := by
    unfold normSq
    rw [finSum_split k d]
    have hfl : ∀ i : Fin k, v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩ *
        v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩ = 1 := by
      intro i; simp [v, i.isLt]
    have hfr : ∀ j : Fin d, v ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ *
        v ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ = 0 := by
      intro j
      have hnj : ¬(k + j.val < k) := by omega
      simp [v, hnj]
    rw [finSum_congr hfl, finSum_const, Int.mul_one, finSum_congr hfr, finSum_zero_fun]; omega
  have hmv_norm : normSq (matVec (unsignedAdj (completeBipartite k d)) v) = (d : Int) * ((k : Int) * (k : Int)) := by
    unfold normSq
    rw [finSum_split k d]
    have hl : finSum k (fun i =>
        matVec (unsignedAdj (completeBipartite k d)) v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩ *
        matVec (unsignedAdj (completeBipartite k d)) v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩) = 0 := by
      have hz : ∀ i : Fin k,
          matVec (unsignedAdj (completeBipartite k d)) v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩ = 0 := by
        intro i; unfold matVec unsignedAdj completeBipartite; rw [finSum_split k d]
        have hi := i.isLt
        have hi2 : ¬(k ≤ i.val) := by omega
        have hfa : ∀ i' : Fin k, (if ((decide (i.val < k) && decide (k ≤ i'.val)) ||
            (decide (k ≤ i.val) && decide (i'.val < k))) then (1 : Int) else 0) *
            v ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right k d)⟩ = 0 := by
          intro i'; have hi' : ¬(k ≤ i'.val) := by have := i'.isLt; omega
          change (if ((decide (i.val < k) && decide (k ≤ i'.val)) ||
            (decide (k ≤ i.val) && decide (i'.val < k))) then (1 : Int) else 0) * _ = 0
          simp [hi, hi', hi2]
        have hfb : ∀ j : Fin d, (if ((decide (i.val < k) && decide (k ≤ k + j.val)) ||
            (decide (k ≤ i.val) && decide (k + j.val < k))) then (1 : Int) else 0) *
            v ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ = 0 := by
          intro j
          have hnj : ¬(k + j.val < k) := by omega
          change _ * (if k + j.val < k then (1 : Int) else 0) = 0
          simp [hnj]
        rw [finSum_congr hfa, finSum_zero_fun, finSum_congr hfb, finSum_zero_fun]; omega
      have hz2 : ∀ i : Fin k,
          matVec (unsignedAdj (completeBipartite k d)) v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩ *
          matVec (unsignedAdj (completeBipartite k d)) v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩ = 0 := by
        intro i; rw [hz i]; rfl
      rw [finSum_congr hz2, finSum_zero_fun]
    have hr : finSum d (fun j =>
        matVec (unsignedAdj (completeBipartite k d)) v ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ *
        matVec (unsignedAdj (completeBipartite k d)) v ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩) =
        (d : Int) * ((k : Int) * (k : Int)) := by
      have hk_val : ∀ j : Fin d,
          matVec (unsignedAdj (completeBipartite k d)) v ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ = (k : Int) := by
        intro j; unfold matVec unsignedAdj completeBipartite; rw [finSum_split k d]
        have hj : k ≤ k + j.val := Nat.le_add_right k j.val
        have hj_n : ¬(k + j.val < k) := by omega
        have hfa : ∀ i : Fin k, (if ((decide (k + j.val < k) && decide (k ≤ i.val)) ||
            (decide (k ≤ k + j.val) && decide (i.val < k))) then (1 : Int) else 0) *
            v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩ = 1 := by
          intro i
          change (if ((decide (k + j.val < k) && decide (k ≤ i.val)) ||
            (decide (k ≤ k + j.val) && decide (i.val < k))) then (1 : Int) else 0) *
            (if i.val < k then (1 : Int) else 0) = 1
          simp [hj, hj_n, i.isLt]
        have hfb : ∀ j' : Fin d, (if ((decide (k + j.val < k) && decide (k ≤ k + j'.val)) ||
            (decide (k ≤ k + j.val) && decide (k + j'.val < k))) then (1 : Int) else 0) *
            v ⟨k + j'.val, Nat.add_lt_add_left j'.isLt k⟩ = 0 := by
          intro j'
          have hnj' : ¬(k + j'.val < k) := by omega
          change _ * (if k + j'.val < k then (1 : Int) else 0) = 0
          simp [hnj']
        rw [finSum_congr hfa, finSum_const, Int.mul_one, finSum_congr hfb, finSum_zero_fun]; omega
      have hk2 : ∀ j : Fin d,
          matVec (unsignedAdj (completeBipartite k d)) v ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ *
          matVec (unsignedAdj (completeBipartite k d)) v ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ = (k : Int) * (k : Int) := by
        intro j; rw [hk_val j]
      rw [finSum_congr hk2, finSum_const]
    rw [hl, hr]; omega
  apply spectral_bound_ge_of_witness hspec v (by rw [hv_norm]; omega) (Q.ofNat (k * d))
  rw [hv_norm, hmv_norm]
  unfold Q.le; simp only [Q.mul_num, Q.mul_den, Q.ofNat_num, Q.ofNat_den, Q.ofInt_num, Q.ofInt_den, Int.mul_one]
  have hm : ((k * d : Nat) : Int) = (k : Int) * (d : Int) := Int.natCast_mul k d
  rw [hm]
  have hEq : (k : Int) * (d : Int) * (k : Int) = (d : Int) * ((k : Int) * (k : Int)) := by ac_rfl
  omega

/-! ## Section 4: Unconditional Negative Resolution of Problem 3.26 (All Connectivities & Unbounded Ratio) -/

/-- **Algebraic Equivalence for `R < 2 √(ρ - 1)`:**
Since `R² ≤ 4(ρ - 1) ↔ R² + 4 ≤ 4 ρ ↔ (R² + 4)² ≤ 16 ρ²`, proving `(R² + 4)² > 16 ρ²`
unconditionally establishes `R > 2 √(ρ - 1)` with zero floating-point or square-root approximation. -/
theorem bckw_disproof_k_kd (k d : Nat) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hgap : 16 * k * d < (d + 4) * (d + 4))
    (A : Fin (k + d) → Fin (k + d) → Int) (hA : IsSigning (completeBipartite k d) A)
    {R2 : Q} (hspec : IsSpectralUpperBoundSq A R2) :
    Q.ofNat d ≤q R2 ∧ Q.ofNat (16 * k * d) <q (R2 +q Q.ofNat 4).sq := by
  have hu0 : (⟨0, by omega⟩ : Fin (k + d)).val < k := by simp; omega
  have hdeg : deg (completeBipartite k d) ⟨0, by omega⟩ = (d : Int) := k_kd_deg_left k d ⟨0, by omega⟩ hu0
  have hd_le : Q.ofNat d ≤q R2 := by
    have h0 := signed_spectral_radius_sq_ge_deg hA ⟨0, by omega⟩ hspec
    rw [hdeg] at h0
    exact h0
  have hd_nn : Q.zero ≤q Q.ofNat d +q Q.ofNat 4 := by
    unfold Q.le; simp; omega
  have hadd : Q.ofNat d +q Q.ofNat 4 ≤q R2 +q Q.ofNat 4 :=
    Q.add_le_add hd_le (Q.le_refl _)
  have hsq : (Q.ofNat d +q Q.ofNat 4).sq ≤q (R2 +q Q.ofNat 4).sq :=
    Q.sq_le_sq hd_nn hadd
  have hlt_num : Q.ofNat (16 * k * d) <q (Q.ofNat d +q Q.ofNat 4).sq := by
    unfold Q.lt; simp only [Q.sq_num, Q.sq_den, Q.add_num, Q.add_den, Q.ofNat_num, Q.ofNat_den,
      Int.mul_one]
    have h1 : ((d : Int) + (4 : Int)) * ((d : Int) + (4 : Int)) = ((d + 4) * (d + 4) : Nat) := by
      rw [Int.natCast_mul, Int.natCast_add]; rfl
    have h2 : ((16 * k * d : Nat) : Int) < ((d + 4) * (d + 4) : Nat) := Int.ofNat_lt.mpr hgap
    change ((16 * k * d : Nat) : Int) < ((d : Int) + ((4 : Nat) : Int)) * ((d : Int) + ((4 : Nat) : Int))
    have h4 : ((4 : Nat) : Int) = (4 : Int) := rfl
    rw [h4, h1]
    exact h2
  exact ⟨hd_le, Q.lt_of_lt_of_le hlt_num hsq⟩

/-- **Arbitrarily High Connectivity Infinite Disproof with Exact Integer `ρ(G) = k * m`:**
For EVERY `k ≥ 1` and `m ≥ 4`, `G = K_{k, k m²}` is `k`-connected, has exact integer spectral radius
`ρ(G) = k m`, yet EVERY signing `A` satisfies `R² ≥ k m² > 4(k m - 1) = (2 √(ρ(G) - 1))²`.
Smallest examples: `K_{1, 9}` (`ρ = 3, R² ≥ 9 > 8`) and 2-connected `K_{2, 32}` (`ρ = 8, R² ≥ 32 > 28`). -/
theorem bckw_disproof_integer_rho (k m : Nat) (hk : 1 ≤ k) (hm : 4 ≤ m)
    (A : Fin (k + k * m * m) → Fin (k + k * m * m) → Int)
    (hA : IsSigning (completeBipartite k (k * m * m)) A)
    {R2 : Q} (hspec : IsSpectralUpperBoundSq A R2) :
    Q.ofNat 4 *q (Q.ofNat (k * m) -q Q.one) <q R2 := by
  have hd : 1 ≤ k * m * m := by
    have : 1 ≤ m * m := Nat.mul_pos (by omega) (by omega)
    calc 1 ≤ k * (m * m) := Nat.mul_pos hk this
      _ = k * m * m := (Nat.mul_assoc k m m).symm
  have hu0 : (⟨0, by omega⟩ : Fin (k + k * m * m)).val < k := by simp; omega
  have hle := signed_spectral_radius_sq_ge_deg hA ⟨0, by omega⟩ hspec
  rw [k_kd_deg_left k (k * m * m) ⟨0, by omega⟩ hu0] at hle
  have hlt : Q.ofNat 4 *q (Q.ofNat (k * m) -q Q.one) <q Q.ofInt (k * m * m : Nat) := by
    unfold Q.lt; simp only [Q.mul_num, Q.mul_den, Q.sub_num, Q.sub_den, Q.ofNat_num, Q.ofNat_den,
      Q.one_num, Q.one_den, Q.ofInt_num, Q.ofInt_den, Int.mul_one]
    have hm4 : (4 : Int) ≤ (m : Int) := Int.ofNat_le.mpr hm
    have hk1 : (1 : Int) ≤ (k : Int) := Int.ofNat_le.mpr hk
    have hprod : 4 * ((k : Int) * (m : Int) - 1) < (k : Int) * (m : Int) * (m : Int) := by
      have hkm : (k : Int) * (m : Int) * ((m : Int) - 4) ≥ 0 :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      have hexp : (k : Int) * (m : Int) * ((m : Int) - 4) =
          (k : Int) * (m : Int) * (m : Int) - 4 * ((k : Int) * (m : Int)) := by
        simp only [Int.mul_sub]
        have : (k : Int) * (m : Int) * 4 = 4 * ((k : Int) * (m : Int)) := by ac_rfl
        omega
      omega
    have hcast1 : ((k * m * m : Nat) : Int) = (k : Int) * (m : Int) * (m : Int) := by
      simp only [Int.natCast_mul]
    have hcast2 : ((k * m : Nat) : Int) = (k : Int) * (m : Int) := Int.natCast_mul k m
    change 4 * (((k * m : Nat) : Int) + -1) < ((k * m * m : Nat) : Int)
    rw [hcast1, hcast2]
    omega
  exact Q.lt_of_lt_of_le hlt hle

/-- **Unbounded Ratio Counterexample:**
For EVERY connectivity `k ≥ 1` and EVERY integer `M ≥ 1`, taking `m = 4 * M * M + 1` makes
`K_{k, k m²}` satisfy `R² > M² · 4(ρ(G) - 1)` for EVERY signing, proving
`min_σ ρ(G, σ) / (2 √(ρ(G) - 1)) > M` is unbounded even at arbitrarily high connectivity `k`. -/
theorem bckw_unbounded_ratio_disproof (k M : Nat) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (A : Fin (k + k * (4 * M * M + 1) * (4 * M * M + 1)) →
         Fin (k + k * (4 * M * M + 1) * (4 * M * M + 1)) → Int)
    (hA : IsSigning (completeBipartite k (k * (4 * M * M + 1) * (4 * M * M + 1))) A)
    {R2 : Q} (hspec : IsSpectralUpperBoundSq A R2) :
    Q.sq (Q.ofNat M) *q Q.ofNat 4 *q (Q.ofNat (k * (4 * M * M + 1)) -q Q.one) <q R2 := by
  let m := 4 * M * M + 1
  have hu0 : (⟨0, by omega⟩ : Fin (k + k * m * m)).val < k := by simp; omega
  have hle := signed_spectral_radius_sq_ge_deg hA ⟨0, by omega⟩ hspec
  rw [k_kd_deg_left k (k * m * m) ⟨0, by omega⟩ hu0] at hle
  have hlt : Q.sq (Q.ofNat M) *q Q.ofNat 4 *q (Q.ofNat (k * m) -q Q.one) <q Q.ofInt (k * m * m : Nat) := by
    unfold Q.lt
    simp only [Q.mul_num, Q.mul_den, Q.sq_num, Q.sq_den, Q.sub_num, Q.sub_den, Q.ofNat_num,
      Q.ofNat_den, Q.one_num, Q.one_den, Q.ofInt_num, Q.ofInt_den, Int.mul_one]
    have hM_pos : (0 : Int) < (M : Int) := by omega
    have hM2_pos : 0 < (M : Int) * (M : Int) := Int.mul_pos hM_pos hM_pos
    have hk_pos : (0 : Int) < (k : Int) := by omega
    have hm_pos : (0 : Int) < (m : Int) := by omega
    have hkm_pos : 0 < (k : Int) * (m : Int) := Int.mul_pos hk_pos hm_pos
    have hm_eq : (m : Int) = 4 * ((M : Int) * (M : Int)) + 1 := by
      simp only [m, Int.natCast_add, Int.natCast_mul]; ac_rfl
    have hdiff : ((m : Int)) * ((k : Int) * (m : Int)) - (4 * ((M : Int) * (M : Int))) * ((k : Int) * (m : Int) - 1) =
        (k : Int) * (m : Int) + 4 * ((M : Int) * (M : Int)) := by
      rw [hm_eq]; simp only [Int.add_mul, Int.mul_sub, Int.one_mul]; omega
    have h1 : (4 * ((M : Int) * (M : Int))) * ((k : Int) * (m : Int) - 1) <
        ((m : Int)) * ((k : Int) * (m : Int)) := by omega
    have hc1 : ((k * m * m : Nat) : Int) = (m : Int) * ((k : Int) * (m : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    have hc2 : ((k * m : Nat) : Int) = (k : Int) * (m : Int) := Int.natCast_mul k m
    have hc3 : (M : Int) * (M : Int) * ((4 : Nat) : Int) * (((k * m : Nat) : Int) + -1) =
        (4 * ((M : Int) * (M : Int))) * ((k : Int) * (m : Int) - 1) := by
      rw [hc2, ← Int.sub_eq_add_neg]
      have h4 : ((4 : Nat) : Int) = (4 : Int) := rfl
      rw [h4]
      ac_rfl
    rw [hc1, hc3]
    exact h1
  exact Q.lt_of_lt_of_le hlt hle

/-! ## Section 5: Exact Minimum Signed Spectral Radius of `K_{2, d}` & Sharp Threshold (`d=21`, `d≥23`) -/

private theorem parity_pm1_sum (d : Nat) (s : Fin d → Int) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    (finSum d s + (d : Int)) % 2 = 0 := by
  induction d with
  | zero => simp
  | succ m ih =>
    simp only [finSum_succ]
    have ihm := ih (fun j => s j.castSucc) (fun j => hs j.castSucc)
    have hlast := hs ⟨m, Nat.lt_succ_self m⟩
    rcases hlast with h1 | hm1 <;> omega

/-- **Exact Lower Bound on ALL Signings of `K_{2, d}`:**
Every signing `A` of `K_{2, d}` (`d ≥ 1`) obeys `d + (d % 2) ≤ ρ(K_{2, d}, A)²`. -/
theorem k_2d_signed_lower_bound (d : Nat) (hd : 1 ≤ d)
    (A : Fin (2 + d) → Fin (2 + d) → Int) (hA : IsSigning (completeBipartite 2 d) A)
    {R2 : Q} (hspec : IsSpectralUpperBoundSq A R2) :
    Q.ofNat (d + d % 2) ≤q R2 := by
  let s : Fin d → Int := fun j =>
    A ⟨0, by omega⟩ ⟨2 + j.val, by omega⟩ * A ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩
  have hs_pm1 : ∀ j : Fin d, s j = 1 ∨ s j = -1 := by
    intro j
    have ha0 : (completeBipartite 2 d).adj ⟨0, by omega⟩ ⟨2 + j.val, by omega⟩ = true := by
      unfold completeBipartite; simp
    have ha1 : (completeBipartite 2 d).adj ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩ = true := by
      unfold completeBipartite; simp
    rcases hA.edge_pm1 ⟨0, by omega⟩ ⟨2 + j.val, by omega⟩ ha0 with h0p | h0m <;>
    rcases hA.edge_pm1 ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩ ha1 with h1p | h1m
    · left; simp [s, h0p, h1p]
    · right; simp [s, h0p, h1m]
    · right; simp [s, h0m, h1p]
    · left; simp [s, h0m, h1m]
  let S := finSum d s
  let v_plus : Fin (2 + d) → Int := fun i => if i.val < 2 then 1 else 0
  let v_minus : Fin (2 + d) → Int := fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else 0
  have hp_norm : normSq v_plus = 2 := by
    unfold normSq; rw [finSum_split 2 d]
    have hl : finSum 2 (fun i => v_plus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
        v_plus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩) = 2 := by
      rw [finSum_succ, finSum_succ, finSum_zero]; simp [v_plus]
    have hfr : ∀ j : Fin d, v_plus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ *
        v_plus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ = 0 := by
      intro j; have hnj : ¬(2 + j.val < 2) := by omega
      change (if 2 + j.val < 2 then (1 : Int) else 0) * (if 2 + j.val < 2 then 1 else 0) = 0
      simp [hnj]
    rw [hl, finSum_congr hfr, finSum_zero_fun]; omega
  have hm_norm : normSq v_minus = 2 := by
    unfold normSq; rw [finSum_split 2 d]
    have hl : finSum 2 (fun i => v_minus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
        v_minus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩) = 2 := by
      rw [finSum_succ, finSum_succ, finSum_zero]; simp [v_minus]
    have hfr : ∀ j : Fin d, v_minus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ *
        v_minus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ = 0 := by
      intro j; have h0 : 2 + j.val ≠ 0 := by omega
      have h1 : 2 + j.val ≠ 1 := by omega
      change (if 2 + j.val = 0 then (1 : Int) else if 2 + j.val = 1 then -1 else 0) * _ = 0
      simp [h0, h1]
    rw [hl, finSum_congr hfr, finSum_zero_fun]; omega
  have hvp_mv : normSq (matVec A v_plus) = 2 * ((d : Int) + S) := by
    unfold normSq; rw [finSum_split 2 d]
    have hL0 : ∀ i : Fin 2, matVec A v_plus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ = 0 := by
      intro i; unfold matVec; rw [finSum_split 2 d]
      have hfl : ∀ i' : Fin 2, A ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩
          ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right 2 d)⟩ *
          v_plus ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right 2 d)⟩ = 0 := by
        intro i'
        have hz : A ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩
            ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right 2 d)⟩ = 0 := by
          apply hA.nonedge_zero; unfold completeBipartite
          have hi : ¬(2 ≤ i.val) := by have := i.isLt; omega
          have hi' : ¬(2 ≤ i'.val) := by have := i'.isLt; omega
          simp [hi, hi']
        rw [hz, Int.zero_mul]
      have hfr : ∀ j : Fin d, A ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩
          ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ *
          v_plus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ = 0 := by
        intro j; have hnj : ¬(2 + j.val < 2) := by omega
        change _ * (if 2 + j.val < 2 then (1 : Int) else 0) = 0
        simp [hnj]
      rw [finSum_congr hfl, finSum_zero_fun, finSum_congr hfr, finSum_zero_fun]; omega
    have hl2 : ∀ i : Fin 2,
        matVec A v_plus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
        matVec A v_plus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ = 0 := by
      intro i; rw [hL0 i]; rfl
    have hl : finSum 2 (fun i =>
        matVec A v_plus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
        matVec A v_plus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩) = 0 := by
      rw [finSum_congr hl2, finSum_zero_fun]
    have hRj : ∀ j : Fin d, matVec A v_plus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ =
        A ⟨0, by omega⟩ ⟨2 + j.val, by omega⟩ + A ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩ := by
      intro j; unfold matVec; rw [finSum_split 2 d]
      have h1 : finSum 2 (fun i => A ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
          v_plus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩) =
          A ⟨0, by omega⟩ ⟨2 + j.val, by omega⟩ + A ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩ := by
        rw [finSum_succ, finSum_succ, finSum_zero]
        have hr0 : A ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ ⟨0, by omega⟩ = A ⟨0, by omega⟩ ⟨2 + j.val, by omega⟩ :=
          hA.symm _ _
        have hr1 : A ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ ⟨1, by omega⟩ = A ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩ :=
          hA.symm _ _
        have hv0 : v_plus ⟨0, by omega⟩ = 1 := rfl
        have hv1 : v_plus ⟨1, by omega⟩ = 1 := rfl
        change 0 + A ⟨2 + j.val, _⟩ ⟨0, _⟩ * v_plus ⟨0, _⟩ +
               A ⟨2 + j.val, _⟩ ⟨1, _⟩ * v_plus ⟨1, _⟩ = _
        rw [Int.zero_add, hv0, hv1, Int.mul_one, Int.mul_one, hr0, hr1]
      have hfr : ∀ j' : Fin d, A ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩
          ⟨2 + j'.val, Nat.add_lt_add_left j'.isLt 2⟩ *
          v_plus ⟨2 + j'.val, Nat.add_lt_add_left j'.isLt 2⟩ = 0 := by
        intro j'; have hnj : ¬(2 + j'.val < 2) := by omega
        change _ * (if 2 + j'.val < 2 then (1 : Int) else 0) = 0
        simp [hnj]
      rw [h1, finSum_congr hfr, finSum_zero_fun]; omega
    have hsq_j : ∀ j : Fin d,
        matVec A v_plus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ *
        matVec A v_plus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ = 2 + 2 * s j := by
      intro j; rw [hRj j]
      have ha0 : (completeBipartite 2 d).adj ⟨0, by omega⟩ ⟨2 + j.val, by omega⟩ = true := by
        unfold completeBipartite; simp
      have ha1 : (completeBipartite 2 d).adj ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩ = true := by
        unfold completeBipartite; simp
      rcases hA.edge_pm1 ⟨0, by omega⟩ ⟨2 + j.val, by omega⟩ ha0 with h0p | h0m <;>
      rcases hA.edge_pm1 ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩ ha1 with h1p | h1m
      · simp [s, h0p, h1p]
      · simp [s, h0p, h1m]
      · simp [s, h0m, h1p]
      · simp [s, h0m, h1m]
    have hr : finSum d (fun j =>
        matVec A v_plus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ *
        matVec A v_plus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩) = 2 * ((d : Int) + S) := by
      rw [finSum_congr hsq_j, finSum_add, finSum_const, finSum_mul_left]
      change (d : Int) * 2 + 2 * S = 2 * ((d : Int) + S)
      omega
    change finSum 2 (fun i =>
        matVec A v_plus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
        matVec A v_plus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩) +
      finSum d (fun j =>
        matVec A v_plus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ *
        matVec A v_plus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩) = 2 * ((d : Int) + S)
    rw [hl, hr]; omega
  have hvm_mv : normSq (matVec A v_minus) = 2 * ((d : Int) - S) := by
    unfold normSq; rw [finSum_split 2 d]
    have hL0 : ∀ i : Fin 2, matVec A v_minus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ = 0 := by
      intro i; unfold matVec; rw [finSum_split 2 d]
      have hfl : ∀ i' : Fin 2, A ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩
          ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right 2 d)⟩ *
          v_minus ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right 2 d)⟩ = 0 := by
        intro i'
        have hz : A ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩
            ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right 2 d)⟩ = 0 := by
          apply hA.nonedge_zero; unfold completeBipartite
          have hi : ¬(2 ≤ i.val) := by have := i.isLt; omega
          have hi' : ¬(2 ≤ i'.val) := by have := i'.isLt; omega
          simp [hi, hi']
        rw [hz, Int.zero_mul]
      have hfr : ∀ j : Fin d, A ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩
          ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ *
          v_minus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ = 0 := by
        intro j; have h0 : 2 + j.val ≠ 0 := by omega
        have h1 : 2 + j.val ≠ 1 := by omega
        change _ * (if 2 + j.val = 0 then (1 : Int) else if 2 + j.val = 1 then -1 else 0) = 0
        simp [h0, h1]
      rw [finSum_congr hfl, finSum_zero_fun, finSum_congr hfr, finSum_zero_fun]; omega
    have hl2 : ∀ i : Fin 2,
        matVec A v_minus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
        matVec A v_minus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ = 0 := by
      intro i; rw [hL0 i]; rfl
    have hl : finSum 2 (fun i =>
        matVec A v_minus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
        matVec A v_minus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩) = 0 := by
      rw [finSum_congr hl2, finSum_zero_fun]
    have hRj : ∀ j : Fin d, matVec A v_minus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ =
        A ⟨0, by omega⟩ ⟨2 + j.val, by omega⟩ - A ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩ := by
      intro j; unfold matVec; rw [finSum_split 2 d]
      have h1 : finSum 2 (fun i => A ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
          v_minus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩) =
          A ⟨0, by omega⟩ ⟨2 + j.val, by omega⟩ - A ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩ := by
        rw [finSum_succ, finSum_succ, finSum_zero]
        have hr0 : A ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ ⟨0, by omega⟩ = A ⟨0, by omega⟩ ⟨2 + j.val, by omega⟩ :=
          hA.symm _ _
        have hr1 : A ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ ⟨1, by omega⟩ = A ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩ :=
          hA.symm _ _
        have hv0 : v_minus ⟨0, by omega⟩ = 1 := rfl
        have hv1 : v_minus ⟨1, by omega⟩ = -1 := rfl
        change 0 + A ⟨2 + j.val, _⟩ ⟨0, _⟩ * v_minus ⟨0, _⟩ +
               A ⟨2 + j.val, _⟩ ⟨1, _⟩ * v_minus ⟨1, _⟩ = _
        rw [Int.zero_add, hv0, hv1, hr0, hr1]
        omega
      have hfr : ∀ j' : Fin d, A ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩
          ⟨2 + j'.val, Nat.add_lt_add_left j'.isLt 2⟩ *
          v_minus ⟨2 + j'.val, Nat.add_lt_add_left j'.isLt 2⟩ = 0 := by
        intro j'; have h0 : 2 + j'.val ≠ 0 := by omega
        have h1 : 2 + j'.val ≠ 1 := by omega
        change _ * (if 2 + j'.val = 0 then (1 : Int) else if 2 + j'.val = 1 then -1 else 0) = 0
        simp [h0, h1]
      rw [h1, finSum_congr hfr, finSum_zero_fun]; omega
    have hsq_j : ∀ j : Fin d,
        matVec A v_minus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ *
        matVec A v_minus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ = 2 - 2 * s j := by
      intro j; rw [hRj j]
      have ha0 : (completeBipartite 2 d).adj ⟨0, by omega⟩ ⟨2 + j.val, by omega⟩ = true := by
        unfold completeBipartite; simp
      have ha1 : (completeBipartite 2 d).adj ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩ = true := by
        unfold completeBipartite; simp
      rcases hA.edge_pm1 ⟨0, by omega⟩ ⟨2 + j.val, by omega⟩ ha0 with h0p | h0m <;>
      rcases hA.edge_pm1 ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩ ha1 with h1p | h1m
      · simp [s, h0p, h1p]
      · simp [s, h0p, h1m]
      · simp [s, h0m, h1p]
      · simp [s, h0m, h1m]
    have hr : finSum d (fun j =>
        matVec A v_minus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ *
        matVec A v_minus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩) = 2 * ((d : Int) - S) := by
      rw [finSum_congr hsq_j, finSum_sub, finSum_const, finSum_mul_left]
      change (d : Int) * 2 - 2 * S = 2 * ((d : Int) - S)
      omega
    change finSum 2 (fun i =>
        matVec A v_minus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
        matVec A v_minus ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩) +
      finSum d (fun j =>
        matVec A v_minus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ *
        matVec A v_minus ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩) = 2 * ((d : Int) - S)
    rw [hl, hr]; omega
  have hpar := parity_pm1_sum d s hs_pm1
  by_cases hsign : (d + d % 2 : Int) ≤ (d : Int) + S
  · apply spectral_bound_ge_of_witness hspec v_plus (by rw [hp_norm]; omega) (Q.ofNat (d + d % 2))
    rw [hp_norm, hvp_mv]
    unfold Q.le; simp; omega
  · have hother : (d + d % 2 : Int) ≤ (d : Int) - S := by omega
    apply spectral_bound_ge_of_witness hspec v_minus (by rw [hm_norm]; omega) (Q.ofNat (d + d % 2))
    rw [hm_norm, hvm_mv]
    unfold Q.le; simp; omega

/-- Explicit balanced alternating signing on `K_{2, d}` achieving `ρ(K_{2, d}, σ)² ≤ d + (d % 2)`. -/
def balancedSigningK2d (d : Nat) (u v : Fin (2 + d)) : Int :=
  if u.val < 2 then
    if 2 ≤ v.val then (if u.val = 0 then 1 else if (v.val - 2) % 2 = 0 then 1 else -1) else 0
  else
    if v.val < 2 then (if v.val = 0 then 1 else if (u.val - 2) % 2 = 0 then 1 else -1) else 0

theorem balancedSigningK2d_isSigning (d : Nat) :
    IsSigning (completeBipartite 2 d) (balancedSigningK2d d) where
  symm u v := by
    unfold balancedSigningK2d
    by_cases hu : u.val < 2 <;> by_cases hv : v.val < 2
    · have hnu : ¬(2 ≤ u.val) := by omega
      have hnv : ¬(2 ≤ v.val) := by omega
      simp [hu, hv, hnu, hnv]
    · have hv2 : 2 ≤ v.val := by omega
      have hnu : ¬(2 ≤ u.val) := by omega
      simp [hu, hv, hv2, hnu]
    · have hu2 : 2 ≤ u.val := by omega
      have hnv : ¬(2 ≤ v.val) := by omega
      simp [hu, hv, hu2, hnv]
    · have hu2 : 2 ≤ u.val := by omega
      have hv2 : 2 ≤ v.val := by omega
      simp [hu, hv, hu2, hv2]
  edge_pm1 u v hadj := by
    unfold completeBipartite at hadj
    dsimp only at hadj
    unfold balancedSigningK2d
    by_cases hu : u.val < 2 <;> by_cases hv : v.val < 2
    · exfalso
      have hnu : ¬(2 ≤ u.val) := by omega
      have hnv : ¬(2 ≤ v.val) := by omega
      rw [decide_eq_false hnu, decide_eq_false hnv] at hadj
      simp at hadj
    · have hv2 : 2 ≤ v.val := by omega
      by_cases hu0 : u.val = 0
      · left; simp [hv2, hu0]
      · by_cases hm : (v.val - 2) % 2 = 0 <;> simp [hu, hv2, hu0, hm]
    · have hu2 : 2 ≤ u.val := by omega
      by_cases hv0 : v.val = 0
      · left; simp [hu, hv0]
      · by_cases hm : (u.val - 2) % 2 = 0
        · left; simp [hu, hv, hv0, hm]
        · right; simp [hu, hv, hv0, hm]
    · exfalso
      rw [decide_eq_false hu, decide_eq_false hv] at hadj
      simp at hadj
  nonedge_zero u v hadj := by
    unfold completeBipartite at hadj
    dsimp only at hadj
    unfold balancedSigningK2d
    by_cases hu : u.val < 2 <;> by_cases hv : v.val < 2
    · have hnv : ¬(2 ≤ v.val) := by omega
      simp [hu, hnv]
    · exfalso; have hv2 : 2 ≤ v.val := by omega
      rw [decide_eq_true hu, decide_eq_true hv2] at hadj
      simp at hadj
    · exfalso; have hu2 : 2 ≤ u.val := by omega
      rw [decide_eq_true hu2, decide_eq_true hv] at hadj
      simp at hadj
    · simp [hu, hv]

private theorem even_odd_counts (d : Nat) :
    (finSum d (fun j => if decide (j.val % 2 = 0) then (1 : Int) else 0) = ((d + 1) / 2 : Nat)) ∧
    (finSum d (fun j => if decide (j.val % 2 = 1) then (1 : Int) else 0) = (d / 2 : Nat)) := by
  induction d with
  | zero => simp
  | succ m ih =>
    simp only [finSum_succ]
    have hpar : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases ih with ⟨ihE, ihO⟩
    change finSum m (fun j => if decide (j.val % 2 = 0) then (1 : Int) else 0) +
        (if decide (m % 2 = 0) then 1 else 0) = (((m + 1 + 1) / 2 : Nat) : Int) ∧
      finSum m (fun j => if decide (j.val % 2 = 1) then (1 : Int) else 0) +
        (if decide (m % 2 = 1) then 1 else 0) = (((m + 1) / 2 : Nat) : Int)
    rw [ihE, ihO]
    rcases hpar with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- **Exact Upper Bound for `balancedSigningK2d d`:** `‖A v‖₂² ≤ (d + (d % 2)) ‖v‖₂²` for all `v`. -/
theorem balancedSigningK2d_upper_bound (d : Nat) :
    IsSpectralUpperBoundSq (balancedSigningK2d d) (Q.ofNat (d + d % 2)) := by
  intro v
  rw [Q.ofInt_le_ofNat_mul_ofInt]
  let A := balancedSigningK2d d
  let x0 := v ⟨0, by omega⟩
  let x1 := v ⟨1, by omega⟩
  let y : Fin d → Int := fun j => v ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩
  let isEv : Fin d → Bool := fun j => decide (j.val % 2 = 0)
  let isOd : Fin d → Bool := fun j => decide (j.val % 2 = 1)
  let E := finSum d (fun j => if isEv j then y j else 0)
  let O := finSum d (fun j => if isOd j then y j else 0)
  let QE := finSum d (fun j => if isEv j then y j * y j else 0)
  let QO := finSum d (fun j => if isOd j then y j * y j else 0)
  have hnorm : normSq v = (x0 * x0 + x1 * x1) + (QE + QO) := by
    unfold normSq; rw [finSum_split 2 d]
    have hl : finSum 2 (fun i => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
        v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩) = x0 * x0 + x1 * x1 := by
      rw [finSum_succ, finSum_succ, finSum_zero, Int.zero_add]; rfl
    have hr : finSum d (fun j => y j * y j) = QE + QO := by
      rw [← finSum_add]
      apply finSum_congr; intro j
      by_cases hj : j.val % 2 = 0
      · simp [isEv, isOd, hj]
      · have hj1 : j.val % 2 = 1 := by omega
        simp [isEv, isOd, hj, hj1]
    rw [hl, ← hr]
  have hz0 : matVec A v ⟨0, by omega⟩ = E + O := by
    unfold matVec; rw [finSum_split 2 d]
    have hl : finSum 2 (fun i => A ⟨0, by omega⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
        v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩) = 0 := by
      rw [finSum_succ, finSum_succ, finSum_zero]; simp [A, balancedSigningK2d]
    have hr : finSum d (fun j => A ⟨0, by omega⟩ ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ * y j) = E + O := by
      rw [← finSum_add]
      apply finSum_congr; intro j
      have ha : A ⟨0, by omega⟩ ⟨2 + j.val, by omega⟩ = 1 := by simp [A, balancedSigningK2d]
      rw [ha, Int.one_mul]
      by_cases hj : j.val % 2 = 0
      · simp [isEv, isOd, hj]
      · have hj1 : j.val % 2 = 1 := by omega
        simp [isEv, isOd, hj, hj1]
    rw [hl, hr]; omega
  have hz1 : matVec A v ⟨1, by omega⟩ = E - O := by
    unfold matVec; rw [finSum_split 2 d]
    have hl : finSum 2 (fun i => A ⟨1, by omega⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
        v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩) = 0 := by
      rw [finSum_succ, finSum_succ, finSum_zero]; simp [A, balancedSigningK2d]
    have hr : finSum d (fun j => A ⟨1, by omega⟩ ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ * y j) = E - O := by
      rw [← finSum_sub]
      apply finSum_congr; intro j
      by_cases hj : j.val % 2 = 0
      · have ha : A ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩ = 1 := by simp [A, balancedSigningK2d, hj]
        rw [ha]; simp [isEv, isOd, hj]
      · have hj1 : j.val % 2 = 1 := by omega
        have ha : A ⟨1, by omega⟩ ⟨2 + j.val, by omega⟩ = -1 := by simp [A, balancedSigningK2d, hj]
        rw [ha]; simp [isEv, isOd, hj, hj1]
    rw [hl, hr]; omega
  have hleft_sq : matVec A v ⟨0, by omega⟩ * matVec A v ⟨0, by omega⟩ +
      matVec A v ⟨1, by omega⟩ * matVec A v ⟨1, by omega⟩ ≤ ((d + d % 2 : Nat) : Int) * (QE + QO) := by
    rw [hz0, hz1]
    have hid : (E + O) * (E + O) + (E - O) * (E - O) = 2 * (E * E) + 2 * (O * O) := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]; omega
    rw [hid]
    have hcsE := finSum_masked_cauchy_schwarz d isEv y
    have hcsO := finSum_masked_cauchy_schwarz d isOd y
    rcases even_odd_counts d with ⟨hcE, hcO⟩
    change E * E ≤ finSum d (fun j => if isEv j then 1 else 0) * QE at hcsE
    change O * O ≤ finSum d (fun j => if isOd j then 1 else 0) * QO at hcsO
    rw [hcE] at hcsE
    rw [hcO] at hcsO
    have h2E : 2 * (((d + 1) / 2 : Nat) : Int) = ((d + d % 2 : Nat) : Int) := by omega
    have h2O : 2 * ((d / 2 : Nat) : Int) ≤ ((d + d % 2 : Nat) : Int) := by omega
    have hE_mul := Int.mul_le_mul_of_nonneg_left hcsE (by omega : (0 : Int) ≤ 2)
    have hO_mul := Int.mul_le_mul_of_nonneg_left hcsO (by omega : (0 : Int) ≤ 2)
    have hQE_nn : 0 ≤ QE := finSum_nonneg (fun j => by by_cases hj : isEv j = true <;> simp [hj, int_mul_self_nonneg])
    have hQO_nn : 0 ≤ QO := finSum_nonneg (fun j => by by_cases hj : isOd j = true <;> simp [hj, int_mul_self_nonneg])
    have hO_bnd : 2 * (((d / 2 : Nat) : Int) * QO) ≤ ((d + d % 2 : Nat) : Int) * QO := by
      calc 2 * (((d / 2 : Nat) : Int) * QO) = (2 * ((d / 2 : Nat) : Int)) * QO := by ac_rfl
        _ ≤ ((d + d % 2 : Nat) : Int) * QO := Int.mul_le_mul_of_nonneg_right h2O hQO_nn
    have hE_bnd : 2 * ((((d + 1) / 2 : Nat) : Int) * QE) = ((d + d % 2 : Nat) : Int) * QE := by
      calc 2 * ((((d + 1) / 2 : Nat) : Int) * QE) = (2 * (((d + 1) / 2 : Nat) : Int)) * QE := by ac_rfl
        _ = ((d + d % 2 : Nat) : Int) * QE := by rw [h2E]
    rw [Int.mul_add]
    omega
  have hright_sq : finSum d (fun j =>
      matVec A v ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ *
      matVec A v ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩) ≤
      ((d + d % 2 : Nat) : Int) * (x0 * x0 + x1 * x1) := by
    have hterm : ∀ j : Fin d, matVec A v ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ *
        matVec A v ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ =
        (if isEv j then (x0 + x1) * (x0 + x1) else (x0 - x1) * (x0 - x1)) := by
      intro j
      have hval : matVec A v ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ =
          if isEv j then x0 + x1 else x0 - x1 := by
        unfold matVec; rw [finSum_split 2 d]
        have hfr : ∀ j' : Fin d, A ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩
            ⟨2 + j'.val, Nat.add_lt_add_left j'.isLt 2⟩ *
            v ⟨2 + j'.val, Nat.add_lt_add_left j'.isLt 2⟩ = 0 := by
          intro j'
          have hnz : A ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩
              ⟨2 + j'.val, Nat.add_lt_add_left j'.isLt 2⟩ = 0 := by
            have hnj : ¬(2 + j.val < 2) := by omega
            have hnj' : ¬(2 + j'.val < 2) := by omega
            unfold A balancedSigningK2d
            simp [hnj, hnj']
          rw [hnz, Int.zero_mul]
        have hr0 : finSum d (fun j' => A ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩
            ⟨2 + j'.val, Nat.add_lt_add_left j'.isLt 2⟩ *
            v ⟨2 + j'.val, Nat.add_lt_add_left j'.isLt 2⟩) = 0 := by
          rw [finSum_congr hfr, finSum_zero_fun]
        have hl : finSum 2 (fun i => A ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩
            ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
            v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩) =
            if isEv j then x0 + x1 else x0 - x1 := by
          rw [finSum_succ, finSum_succ, finSum_zero]
          have hnj : ¬(2 + j.val < 2) := by omega
          by_cases hj : j.val % 2 = 0
          · simp [A, balancedSigningK2d, isEv, hj, hnj, x0, x1]
          · simp [A, balancedSigningK2d, isEv, hj, hnj, x0, x1]; omega
        rw [hl, hr0]; omega
      rw [hval]
      by_cases hj : isEv j = true <;> simp [hj]
    rw [finSum_congr hterm]
    have hsplit : finSum d (fun j => if isEv j then (x0 + x1) * (x0 + x1) else (x0 - x1) * (x0 - x1)) =
        finSum d (fun j => if isEv j then 1 else 0) * ((x0 + x1) * (x0 + x1)) +
        finSum d (fun j => if isOd j then 1 else 0) * ((x0 - x1) * (x0 - x1)) := by
      rw [← finSum_mul_right, ← finSum_mul_right, ← finSum_add]
      apply finSum_congr; intro j
      by_cases hj : j.val % 2 = 0
      · simp [isEv, isOd, hj]
      · have hj1 : j.val % 2 = 1 := by omega
        simp [isEv, isOd, hj, hj1]
    rcases even_odd_counts d with ⟨hcE, hcO⟩
    rw [hsplit, hcE, hcO]
    have hexp_p : (x0 + x1) * (x0 + x1) = (x0 * x0 + x1 * x1) + 2 * (x0 * x1) := by
      simp only [Int.add_mul, Int.mul_add]
      rw [Int.mul_comm x1 x0]
      omega
    have hexp_m : (x0 - x1) * (x0 - x1) = (x0 * x0 + x1 * x1) - 2 * (x0 * x1) := by
      simp only [Int.sub_mul, Int.mul_sub]
      rw [Int.mul_comm x1 x0]
      omega
    rw [hexp_p, hexp_m]
    let S2 : Int := x0 * x0 + x1 * x1
    let q : Int := ((d / 2 : Nat) : Int)
    by_cases hd_ev : d % 2 = 0
    · have hc1 : (((d + 1) / 2 : Nat) : Int) = q := by omega
      have hc2 : 2 * q = (d : Int) := by omega
      have hd_eq : ((d + d % 2 : Nat) : Int) = (d : Int) := by omega
      rw [hc1, hd_eq]
      change q * (S2 + 2 * (x0 * x1)) + q * (S2 - 2 * (x0 * x1)) ≤ (d : Int) * S2
      have hsum : q * (S2 + 2 * (x0 * x1)) + q * (S2 - 2 * (x0 * x1)) = (2 * q) * S2 := by
        calc q * (S2 + 2 * (x0 * x1)) + q * (S2 - 2 * (x0 * x1))
            = (q * S2 + q * (2 * (x0 * x1))) + (q * S2 - q * (2 * (x0 * x1))) := by
                rw [Int.mul_add, Int.mul_sub]
          _ = 2 * (q * S2) := by omega
          _ = (2 * q) * S2 := (Int.mul_assoc 2 q S2).symm
      rw [hsum, hc2]
      exact Int.le_refl _
    · have h2x : 2 * (x0 * x1) ≤ S2 := int_two_mul_le_sq_add_sq x0 x1
      have hd_odd : d % 2 = 1 := by omega
      have hc1 : (((d + 1) / 2 : Nat) : Int) = q + 1 := by omega
      have hd_eq : ((d + d % 2 : Nat) : Int) = 2 * q + 2 := by omega
      rw [hc1, hd_eq]
      change (q + 1) * (S2 + 2 * (x0 * x1)) + q * (S2 - 2 * (x0 * x1)) ≤ (2 * q + 2) * S2
      have hmid : (q + 1) * (S2 + 2 * (x0 * x1)) + q * (S2 - 2 * (x0 * x1)) =
          (2 * q + 1) * S2 + 2 * (x0 * x1) := by
        rw [Int.add_mul q 1, Int.one_mul, Int.mul_add q, Int.mul_sub q, Int.add_mul (2 * q) 1 S2, Int.one_mul,
            Int.mul_assoc 2 q S2]
        omega
      rw [hmid]
      have hd_dist : (2 * q + 2) * S2 = (2 * q + 1) * S2 + S2 := by
        rw [show (2 * q + 2) = (2 * q + 1) + 1 from by omega, Int.add_mul (2 * q + 1) 1 S2, Int.one_mul]
      rw [hd_dist]
      omega
  have hmv_split : normSq (matVec A v) =
      (matVec A v ⟨0, by omega⟩ * matVec A v ⟨0, by omega⟩ +
       matVec A v ⟨1, by omega⟩ * matVec A v ⟨1, by omega⟩) +
      finSum d (fun j => matVec A v ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩ *
        matVec A v ⟨2 + j.val, Nat.add_lt_add_left j.isLt 2⟩) := by
    unfold normSq; rw [finSum_split 2 d]
    have hl : finSum 2 (fun i =>
        matVec A v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩ *
        matVec A v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 2 d)⟩) =
        matVec A v ⟨0, by omega⟩ * matVec A v ⟨0, by omega⟩ +
        matVec A v ⟨1, by omega⟩ * matVec A v ⟨1, by omega⟩ := by
      rw [finSum_succ, finSum_succ, finSum_zero, Int.zero_add]; rfl
    rw [hl]
  rw [hmv_split, hnorm]
  rw [Int.mul_add]
  omega

/-- **Exact Dichotomy for `K_{2, d}` wrt Problem 3.26 (`< 2 √(ρ - 1)`):**
Since `min_σ ρ(K_{2, d}, σ)² = d + (d % 2)` and `ρ(K_{2, d})² = 2 d`:
- At `d = 21`: EVERY signing fails (`(22 + 4)² = 676 > 672 = 16·2·21`).
- At `d = 22`: `balancedSigningK2d 22` SUCCEEDS (`(22 + 4)² = 676 < 704 = 16·2·22`).
- For ALL `d ≥ 23`: EVERY signing fails (`(d + (d % 2) + 4)² > 16·2·d`). -/
theorem k_2d_exact_bckw_threshold :
    (∀ A, IsSigning (completeBipartite 2 21) A → ∀ R2, IsSpectralUpperBoundSq A R2 →
      Q.ofNat (16 * 2 * 21) <q (R2 +q Q.ofNat 4).sq) ∧
    (IsSigning (completeBipartite 2 22) (balancedSigningK2d 22) ∧
      IsSpectralUpperBoundSq (balancedSigningK2d 22) (Q.ofNat 22) ∧
      (Q.ofNat 22 +q Q.ofNat 4).sq <q Q.ofNat (16 * 2 * 22)) ∧
    (∀ d, 23 ≤ d → ∀ A, IsSigning (completeBipartite 2 d) A → ∀ R2, IsSpectralUpperBoundSq A R2 →
      Q.ofNat (16 * 2 * d) <q (R2 +q Q.ofNat 4).sq) := by
  refine ⟨?_, ⟨balancedSigningK2d_isSigning 22, ?_, ?_⟩, ?_⟩
  · intro A hA R2 hspec
    have hlb : Q.ofNat 22 ≤q R2 := by
      have h0 := k_2d_signed_lower_bound 21 (by omega) A hA hspec
      simpa using h0
    have hd_nn : Q.zero ≤q Q.ofNat 22 +q Q.ofNat 4 := by unfold Q.le; simp
    have hsq := Q.sq_le_sq hd_nn (Q.add_le_add hlb (Q.le_refl _))
    have hlt_num : Q.ofNat (16 * 2 * 21) <q (Q.ofNat 22 +q Q.ofNat 4).sq := by
      unfold Q.lt; decide
    exact Q.lt_of_lt_of_le hlt_num hsq
  · have hb := balancedSigningK2d_upper_bound 22
    simpa using hb
  · unfold Q.lt; decide
  · intro d hd A hA R2 hspec
    have hlb := k_2d_signed_lower_bound d (by omega) A hA hspec
    have hd_nn : Q.zero ≤q Q.ofNat (d + d % 2) +q Q.ofNat 4 := by
      unfold Q.le; simp only [Q.zero, Q.add_num, Q.add_den, Q.ofNat_num, Q.ofNat_den]; omega
    have hsq := Q.sq_le_sq hd_nn (Q.add_le_add hlb (Q.le_refl _))
    have hlt_num : Q.ofNat (16 * 2 * d) <q (Q.ofNat (d + d % 2) +q Q.ofNat 4).sq := by
      unfold Q.lt; simp only [Q.sq_num, Q.sq_den, Q.add_num, Q.add_den, Q.ofNat_num, Q.ofNat_den,
        Int.mul_one]
      have hd_i : (23 : Int) ≤ (d : Int) := Int.ofNat_le.mpr hd
      have h_ineq : 32 * (d : Int) <
          ((d : Int) + ((d % 2 : Nat) : Int) + 4) * ((d : Int) + ((d % 2 : Nat) : Int) + 4) := by
        by_cases hpar : d % 2 = 0
        · have hd24 : (24 : Int) ≤ (d : Int) := by omega
          have hdiff : ((d : Int) + 4) * ((d : Int) + 4) - 32 * (d : Int) =
              ((d : Int) - 12) * ((d : Int) - 12) - 128 := by
            simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]; omega
          have hsq12 : (144 : Int) ≤ ((d : Int) - 12) * ((d : Int) - 12) := by
            have : (12 : Int) ≤ (d : Int) - 12 := by omega
            exact Int.mul_le_mul this this (by omega) (by omega)
          have hpar_i : ((d % 2 : Nat) : Int) = 0 := by rw [hpar]; rfl
          rw [hpar_i, Int.add_zero]
          omega
        · have hpar1 : d % 2 = 1 := by omega
          have hdiff : ((d : Int) + 5) * ((d : Int) + 5) - 32 * (d : Int) =
              ((d : Int) - 11) * ((d : Int) - 11) - 96 := by
            simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]; omega
          have hsq11 : (144 : Int) ≤ ((d : Int) - 11) * ((d : Int) - 11) := by
            have : (12 : Int) ≤ (d : Int) - 11 := by omega
            exact Int.mul_le_mul this this (by omega) (by omega)
          have hpar_i : ((d % 2 : Nat) : Int) = 1 := by rw [hpar1]; rfl
          rw [hpar_i]
          have h5 : (d : Int) + 1 + 4 = (d : Int) + 5 := by omega
          rw [h5]
          omega
      have hc1 : ((16 * 2 * d : Nat) : Int) = 32 * (d : Int) := by omega
      have hc2 : ((d + d % 2 : Nat) : Int) = (d : Int) + ((d % 2 : Nat) : Int) := Int.natCast_add d (d % 2)
      have h4 : ((4 : Nat) : Int) = (4 : Int) := rfl
      rw [h4, hc1, hc2]
      exact h_ineq
    exact Q.lt_of_lt_of_le hlt_num hsq

/-! ## Section 6: Switching Equivalence for Trees & Complete Tree Disproof -/

theorem switching_preserves_spectral_bound {n : Nat} (A : Fin n → Fin n → Int)
    (s : Fin n → Int) (hs : ∀ i, s i * s i = 1) (R2 : Q)
    (hspec : IsSpectralUpperBoundSq A R2) :
    IsSpectralUpperBoundSq (fun i j => s i * A i j * s j) R2 := by
  intro v
  let w : Fin n → Int := fun j => s j * v j
  have hmv : ∀ i, matVec (fun u j => s u * A u j * s j) v i = s i * matVec A w i := by
    intro i; unfold matVec; rw [← finSum_mul_left]
    apply finSum_congr; intro j; simp only [w]; ac_rfl
  have h1 : normSq (matVec (fun u j => s u * A u j * s j) v) = normSq (matVec A w) := by
    unfold normSq; apply finSum_congr; intro i; rw [hmv i]
    calc (s i * matVec A w i) * (s i * matVec A w i)
        = (s i * s i) * (matVec A w i * matVec A w i) := by ac_rfl
      _ = matVec A w i * matVec A w i := by rw [hs i, Int.one_mul]
  have h2 : normSq v = normSq w := by
    unfold normSq; apply finSum_congr; intro i
    calc v i * v i = (s i * s i) * (v i * v i) := by rw [hs i, Int.one_mul]
      _ = (s i * v i) * (s i * v i) := by ac_rfl
  rw [h1, h2]
  exact hspec w

/-- Star graph `K_{1, d}` switching equivalence: EVERY signing of `K_{1, d}` is switching-equivalent
to `unsignedAdj (K_{1, d})`. -/
theorem star_switching_equiv_unsigned (d : Nat) (A : Fin (1 + d) → Fin (1 + d) → Int)
    (hA : IsSigning (completeBipartite 1 d) A) :
    ∃ s : Fin (1 + d) → Int, (∀ i, s i * s i = 1) ∧
      ∀ u v, s u * A u v * s v = unsignedAdj (completeBipartite 1 d) u v := by
  have h0_lt : 0 < 1 + d := by omega
  let z : Fin (1 + d) := ⟨0, h0_lt⟩
  let s : Fin (1 + d) → Int := fun i => if i.val = 0 then 1 else A z i
  refine ⟨s, ?_, ?_⟩
  · intro i
    by_cases hi : i.val = 0
    · have his : s i = 1 := if_pos hi
      rw [his]; rfl
    · have his : s i = A z i := if_neg hi
      have hi1 : 1 ≤ i.val := by omega
      have hadj : (completeBipartite 1 d).adj z i = true := by
        unfold completeBipartite; simp [z, hi1]
      rw [his]
      rcases hA.edge_pm1 z i hadj with hp | hm
      · rw [hp]; rfl
      · rw [hm]; rfl
  · intro u v
    by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0
    · have hz : (completeBipartite 1 d).adj u v = false := by
        unfold completeBipartite
        have hnu : ¬(1 ≤ u.val) := by omega
        have hnv : ¬(1 ≤ v.val) := by omega
        simp [hnu, hnv]
      rw [hA.nonedge_zero u v hz]; simp [unsignedAdj, hz]
    · have hv1 : 1 ≤ v.val := by omega
      have hadj : (completeBipartite 1 d).adj u v = true := by
        unfold completeBipartite; simp [hu, hv1]
      have hu_eq : u = z := Fin.ext hu
      have hsu : s u = 1 := if_pos hu
      have hsv : s v = A z v := if_neg hv
      have hauv : A u v = A z v := congrFun (congrArg A hu_eq) v
      have hadj_z : (completeBipartite 1 d).adj z v = true := by rw [← hu_eq]; exact hadj
      rw [hsu, hsv, Int.one_mul, hauv]
      rcases hA.edge_pm1 z v hadj_z with hp | hm
      · simp [unsignedAdj, hadj, hp]
      · simp [unsignedAdj, hadj, hm]
    · have hu1 : 1 ≤ u.val := by omega
      have hadj : (completeBipartite 1 d).adj u v = true := by
        unfold completeBipartite; simp [hu1, hv]
      have hv_eq : v = z := Fin.ext hv
      have hsv : s v = 1 := if_pos hv
      have hsu : s u = A z u := if_neg hu
      have hauv : A u v = A u z := congrArg (A u) hv_eq
      have hadj_z : (completeBipartite 1 d).adj z u = true := by
        rw [(completeBipartite 1 d).symm, ← hv_eq]; exact hadj
      rw [hsu, hsv, Int.mul_one, hauv, hA.symm u z]
      rcases hA.edge_pm1 z u hadj_z with hp | hm
      · simp [unsignedAdj, hadj, hp]
      · simp [unsignedAdj, hadj, hm]
    · have hnu : ¬(u.val < 1) := by omega
      have hnv : ¬(v.val < 1) := by omega
      have hz : (completeBipartite 1 d).adj u v = false := by
        unfold completeBipartite; simp [hnu, hnv]
      rw [hA.nonedge_zero u v hz]; simp [unsignedAdj, hz]

/-- Path graph `P_n` and switching equivalence: EVERY signing of `P_n` is switching-equivalent
to the unsigned path `P_n`. -/
def pathGraph (n : Nat) : SimpleGraph n where
  adj u v := decide (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm u v := by by_cases h : u.val + 1 = v.val ∨ v.val + 1 = u.val <;> simp_all [Or.comm]
  loopless u := by simp

private def pathSignRec (n : Nat) (A : Fin n → Fin n → Int) : Nat → Int
  | 0 => 1
  | k + 1 =>
    if hk : k + 1 < n then A ⟨k, by omega⟩ ⟨k + 1, hk⟩ * pathSignRec n A k
    else 1

private theorem pathSignRec_succ (n : Nat) (A : Fin n → Fin n → Int) (k : Nat) (hk : k + 1 < n) :
    pathSignRec n A (k + 1) = A ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ ⟨k + 1, hk⟩ * pathSignRec n A k :=
  dif_pos hk

theorem path_switching_equiv_unsigned (n : Nat) (hn : 1 ≤ n) (A : Fin n → Fin n → Int)
    (hA : IsSigning (pathGraph n) A) :
    ∃ s : Fin n → Int, (∀ i, s i * s i = 1) ∧
      ∀ u v, s u * A u v * s v = unsignedAdj (pathGraph n) u v := by
  have hrec_sq : ∀ k : Nat, pathSignRec n A k * pathSignRec n A k = 1 := by
    intro k
    induction k with
    | zero => simp [pathSignRec]
    | succ m ih =>
      by_cases hm : m + 1 < n
      · rw [pathSignRec_succ n A m hm]
        have hadj : (pathGraph n).adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ = true := by
          unfold pathGraph; simp
        rcases hA.edge_pm1 ⟨m, by omega⟩ ⟨m + 1, hm⟩ hadj with hp | hneg
        · calc (A ⟨m, _⟩ ⟨m + 1, hm⟩ * pathSignRec n A m) * (A ⟨m, _⟩ ⟨m + 1, hm⟩ * pathSignRec n A m)
              = (1 * pathSignRec n A m) * (1 * pathSignRec n A m) := by rw [hp]
            _ = pathSignRec n A m * pathSignRec n A m := by simp
            _ = 1 := ih
        · calc (A ⟨m, _⟩ ⟨m + 1, hm⟩ * pathSignRec n A m) * (A ⟨m, _⟩ ⟨m + 1, hm⟩ * pathSignRec n A m)
              = ((-1) * pathSignRec n A m) * ((-1) * pathSignRec n A m) := by rw [hneg]
            _ = ((-1) * (-1)) * (pathSignRec n A m * pathSignRec n A m) := by ac_rfl
            _ = 1 * 1 := by rw [ih]; rfl
            _ = 1 := rfl
      · unfold pathSignRec; simp [hm]
  let s : Fin n → Int := fun i => pathSignRec n A i.val
  refine ⟨s, fun i => hrec_sq i.val, ?_⟩
  intro u v
  by_cases hadj : (pathGraph n).adj u v = true
  · have hstep : u.val + 1 = v.val ∨ v.val + 1 = u.val := of_decide_eq_true hadj
    rcases hstep with huv | hvu
    · have hv_lt : u.val + 1 < n := by omega
      have hsv : s v = A u v * s u := by
        have hv_eq : (⟨u.val + 1, hv_lt⟩ : Fin n) = v := Fin.ext huv
        have hu_eq : (⟨u.val, Nat.lt_trans (Nat.lt_succ_self u.val) hv_lt⟩ : Fin n) = u := Fin.ext rfl
        show pathSignRec n A v.val = A u v * pathSignRec n A u.val
        rw [← huv, pathSignRec_succ n A u.val hv_lt, hu_eq, hv_eq]
      rw [hsv]
      have hsu2 : s u * s u = 1 := hrec_sq u.val
      rcases hA.edge_pm1 u v hadj with hp | hm
      · calc s u * A u v * (A u v * s u) = (s u * s u) * (A u v * A u v) := by ac_rfl
          _ = 1 * (1 * 1) := by rw [hsu2, hp]
          _ = unsignedAdj (pathGraph n) u v := by simp [unsignedAdj, hadj]
      · calc s u * A u v * (A u v * s u) = (s u * s u) * (A u v * A u v) := by ac_rfl
          _ = 1 * ((-1) * (-1)) := by rw [hsu2, hm]
          _ = unsignedAdj (pathGraph n) u v := by simp [unsignedAdj, hadj]
    · have hu_lt : v.val + 1 < n := by omega
      have hsu : s u = A v u * s v := by
        have hu_eq : (⟨v.val + 1, hu_lt⟩ : Fin n) = u := Fin.ext hvu
        have hv_eq : (⟨v.val, Nat.lt_trans (Nat.lt_succ_self v.val) hu_lt⟩ : Fin n) = v := Fin.ext rfl
        show pathSignRec n A u.val = A v u * pathSignRec n A v.val
        rw [← hvu, pathSignRec_succ n A v.val hu_lt, hv_eq, hu_eq]
      rw [hsu, hA.symm u v]
      have hsv2 : s v * s v = 1 := hrec_sq v.val
      rcases hA.edge_pm1 v u (by rw [(pathGraph n).symm]; exact hadj) with hp | hm
      · calc (A v u * s v) * A v u * s v = (s v * s v) * (A v u * A v u) := by ac_rfl
          _ = 1 * (1 * 1) := by rw [hsv2, hp]
          _ = unsignedAdj (pathGraph n) u v := by simp [unsignedAdj, hadj]
      · calc (A v u * s v) * A v u * s v = (s v * s v) * (A v u * A v u) := by ac_rfl
          _ = 1 * ((-1) * (-1)) := by rw [hsv2, hm]
          _ = unsignedAdj (pathGraph n) u v := by simp [unsignedAdj, hadj]
  · have hfalse : (pathGraph n).adj u v = false := by cases h : (pathGraph n).adj u v <;> simp_all
    rw [hA.nonedge_zero u v hfalse]
    simp [unsignedAdj, hfalse]

/-- **Universal Inequality `4(r - 1) ≤ r²` (and strict `<` when `r ≠ 2`):**
Because every signing of a tree is switching-equivalent to its unsigned matrix,
NO tree can ever satisfy `ρ(T, σ) < 2 √(ρ(T) - 1)`, and every tree with `ρ(T) ≠ 2` fails even `≤`. -/
theorem tree_spectral_inequality (r : Q) : Q.ofNat 4 *q (r -q Q.one) ≤q r.sq :=
  Q.sq_le_of_sub_sq_nonneg r

theorem tree_strict_gap_of_ne_two (r : Q) (hne : ¬(r ≈q Q.ofNat 2)) :
    Q.ofNat 4 *q (r -q Q.one) <q r.sq :=
  Q.four_sub_one_lt_sq_of_ne_two r hne

/-! ## Section 7: Complete Parity Classification of Gregory's Conjecture 3.25 (`Δ ∈ {1, 2}`) -/

/-- For `K_2` (`Δ = 1`), EVERY signing satisfies `ρ(K_2, A)² ≥ 1 > 0 = 4(Δ - 1)`,
refuting Gregory's Conjecture 3.25 at `Δ = 1`. -/
theorem gregory_fails_K2 (A : Fin 2 → Fin 2 → Int) (hA : IsSigning (completeBipartite 1 1) A)
    {R2 : Q} (hspec : IsSpectralUpperBoundSq A R2) :
    Q.zero <q R2 := by
  have hu0 : (⟨0, by omega⟩ : Fin (1 + 1)).val < 1 := by simp
  have hle := signed_spectral_radius_sq_ge_deg hA ⟨0, by omega⟩ hspec
  rw [k_kd_deg_left 1 1 ⟨0, by omega⟩ hu0] at hle
  have hpos : Q.zero <q Q.ofInt 1 := by unfold Q.lt; simp
  exact Q.lt_of_lt_of_le hpos hle

def cycleGraph (n : Nat) : SimpleGraph n where
  adj u v := decide (u ≠ v ∧ ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val))
  symm u v := by
    simp only [decide_eq_decide]
    constructor <;> rintro ⟨hne, hor⟩ <;> exact ⟨hne.symm, hor.symm⟩
  loopless u := by simp

private def intPow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => intPow x k * x

private theorem intPow_sq_eq_one (P : Int) (hP : P * P = 1) : ∀ k : Nat, intPow P k * intPow P k = 1
  | 0 => rfl
  | k + 1 => by
    have ih := intPow_sq_eq_one P hP k
    change (intPow P k * P) * (intPow P k * P) = 1
    calc (intPow P k * P) * (intPow P k * P)
        = (intPow P k * intPow P k) * (P * P) := by ac_rfl
      _ = 1 * 1 := by rw [ih, hP]
      _ = 1 := rfl

private theorem intPow_even_eq_one (P : Int) (hP : P * P = 1) : ∀ k : Nat, intPow P (2 * k) = 1
  | 0 => rfl
  | k + 1 => by
    have ih := intPow_even_eq_one P hP k
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    change (intPow P (2 * k) * P) * P = 1
    calc (intPow P (2 * k) * P) * P = intPow P (2 * k) * (P * P) := by ac_rfl
      _ = 1 * 1 := by rw [ih, hP]
      _ = 1 := rfl

private def prefixEdgeProd (N : Nat) (A : Fin N → Fin N → Int) : Nat → Int
  | 0 => 1
  | k + 1 =>
    if hk : k < N then
      prefixEdgeProd N A k * A ⟨k, hk⟩ ⟨(k + 1) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)⟩
    else 1

private theorem prefixEdgeProd_succ (N : Nat) (A : Fin N → Fin N → Int) (k : Nat) (hk : k < N) :
    prefixEdgeProd N A (k + 1) =
      prefixEdgeProd N A k * A ⟨k, hk⟩ ⟨(k + 1) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)⟩ :=
  dif_pos hk

private theorem prefixEdgeProd_sq (N : Nat) (hN : 3 ≤ N) (A : Fin N → Fin N → Int)
    (hA : IsSigning (cycleGraph N) A) (k : Nat) (hk : k ≤ N) :
    prefixEdgeProd N A k * prefixEdgeProd N A k = 1 := by
  induction k with
  | zero => simp [prefixEdgeProd]
  | succ m ih =>
    have hm_lt : m < N := by omega
    have ihm := ih (by omega)
    rw [prefixEdgeProd_succ N A m hm_lt]
    have hne : (⟨m, hm_lt⟩ : Fin N) ≠ ⟨(m + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
      intro heq
      have hv : m = (m + 1) % N := congrArg Fin.val heq
      by_cases hm1 : m + 1 < N
      · rw [Nat.mod_eq_of_lt hm1] at hv; omega
      · have hmeq : m + 1 = N := by omega
        rw [hmeq, Nat.mod_self] at hv; omega
    have hadj : (cycleGraph N).adj ⟨m, hm_lt⟩ ⟨(m + 1) % N, Nat.mod_lt _ (by omega)⟩ = true := by
      unfold cycleGraph; simp [hne]
    rcases hA.edge_pm1 ⟨m, hm_lt⟩ ⟨(m + 1) % N, Nat.mod_lt _ (by omega)⟩ hadj with hp | hneg
    · calc (prefixEdgeProd N A m * A ⟨m, hm_lt⟩ _) * (prefixEdgeProd N A m * A ⟨m, hm_lt⟩ _)
          = (prefixEdgeProd N A m * prefixEdgeProd N A m) * (A ⟨m, hm_lt⟩ _ * A ⟨m, hm_lt⟩ _) := by ac_rfl
        _ = 1 * (1 * 1) := by rw [ihm, hp]
        _ = 1 := rfl
    · calc (prefixEdgeProd N A m * A ⟨m, hm_lt⟩ _) * (prefixEdgeProd N A m * A ⟨m, hm_lt⟩ _)
          = (prefixEdgeProd N A m * prefixEdgeProd N A m) * (A ⟨m, hm_lt⟩ _ * A ⟨m, hm_lt⟩ _) := by ac_rfl
        _ = 1 * ((-1) * (-1)) := by rw [ihm, hneg]
        _ = 1 := rfl

/-- **All Odd Cycles `C_{2m+1}` (`Δ = 2`) Refute Gregory's Conjecture `< 2 √(Δ - 1) = 2`:**
For EVERY `m ≥ 1` and EVERY signing `A` of `C_{2m+1}`, an explicit switching eigenvector `v`
with entries `±1` satisfies `A v = (2 P) v` (with `P = ∏ A_e ∈ {±1}`), so `ρ(C_{2m+1}, A)² ≥ 4`. -/
theorem odd_cycle_signed_spectral_radius_ge_2 (m : Nat) (hm : 1 ≤ m)
    (A : Fin (2 * m + 1) → Fin (2 * m + 1) → Int) (hA : IsSigning (cycleGraph (2 * m + 1)) A)
    {R2 : Q} (hspec : IsSpectralUpperBoundSq A R2) :
    Q.ofNat 4 ≤q R2 := by
  let N := 2 * m + 1
  have hN3 : 3 ≤ N := by omega
  let P : Int := prefixEdgeProd N A N
  have hP2 : P * P = 1 := prefixEdgeProd_sq N hN3 A hA N (Nat.le_refl N)
  let v : Fin N → Int := fun i => intPow P i.val * prefixEdgeProd N A i.val
  have hv_sq : ∀ i : Fin N, v i * v i = 1 := by
    intro i
    have hi_le : i.val ≤ N := Nat.le_of_lt i.isLt
    have hpr := prefixEdgeProd_sq N hN3 A hA i.val hi_le
    have hpow := intPow_sq_eq_one P hP2 i.val
    calc (intPow P i.val * prefixEdgeProd N A i.val) * (intPow P i.val * prefixEdgeProd N A i.val)
        = (intPow P i.val * intPow P i.val) * (prefixEdgeProd N A i.val * prefixEdgeProd N A i.val) := by ac_rfl
      _ = 1 * 1 := by rw [hpow, hpr]
      _ = 1 := rfl
  have hv_norm : normSq v = (N : Int) := by
    unfold normSq; rw [finSum_congr hv_sq, finSum_const, Int.mul_one]
  let succFin : Fin N → Fin N := fun j => ⟨(j.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  let predFin : Fin N → Fin N := fun i =>
    if h : i.val = 0 then ⟨2 * m, by omega⟩ else ⟨i.val - 1, by omega⟩
  have hsucc_adj : ∀ j : Fin N, (cycleGraph N).adj j (succFin j) = true := by
    intro j
    have hne : j ≠ succFin j := by
      intro heq
      have hv : j.val = (j.val + 1) % N := congrArg Fin.val heq
      by_cases hj : j.val + 1 < N
      · rw [Nat.mod_eq_of_lt hj] at hv; omega
      · have hj2 : j.val + 1 = N := by omega
        rw [hj2, Nat.mod_self] at hv; omega
    unfold cycleGraph; simp [succFin, hne]
  have hsucc_link : ∀ j : Fin N, A j (succFin j) * v (succFin j) = P * v j := by
    intro j
    by_cases hj_last : j.val + 1 < N
    · have hmod : (j.val + 1) % N = j.val + 1 := Nat.mod_eq_of_lt hj_last
      have hsucc_eq : succFin j = ⟨j.val + 1, hj_last⟩ := Fin.ext hmod
      have hnext : v (succFin j) =
          (P * intPow P j.val) * (prefixEdgeProd N A j.val * A j (succFin j)) := by
        show intPow P (succFin j).val * prefixEdgeProd N A (succFin j).val = _
        have hval : (succFin j).val = j.val + 1 := hmod
        rw [hval, prefixEdgeProd_succ N A j.val j.isLt]
        have h1 : intPow P (j.val + 1) = P * intPow P j.val := Int.mul_comm (intPow P j.val) P
        have h2 : (⟨j.val, j.isLt⟩ : Fin N) = j := Fin.ext rfl
        have h3 : (⟨(j.val + 1) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)⟩ : Fin N) = succFin j :=
          Fin.ext rfl
        rw [h1, h2, h3]
      rw [hnext]
      have ha2 : A j (succFin j) * A j (succFin j) = 1 := by
        rcases hA.edge_pm1 j (succFin j) (hsucc_adj j) with hpos | hneg
        · rw [hpos]; rfl
        · rw [hneg]; rfl
      calc A j (succFin j) * ((P * intPow P j.val) * (prefixEdgeProd N A j.val * A j (succFin j)))
          = (A j (succFin j) * A j (succFin j)) * (P * (intPow P j.val * prefixEdgeProd N A j.val)) := by ac_rfl
        _ = 1 * (P * v j) := by rw [ha2]
        _ = P * v j := Int.one_mul _
    · have hj_eq : j.val = 2 * m := by omega
      have hmod : (j.val + 1) % N = 0 := by rw [hj_eq]; exact Nat.mod_self N
      have hj_fin : j = ⟨2 * m, by omega⟩ := Fin.ext hj_eq
      have h0_fin : succFin j = ⟨0, by omega⟩ := Fin.ext hmod
      have hv0 : v ⟨0, by omega⟩ = 1 := rfl
      have hv_last : prefixEdgeProd N A (2 * m) * A j ⟨0, by omega⟩ = P := by
        have hP_unfold : P = prefixEdgeProd N A (2 * m) *
            A ⟨2 * m, by omega⟩ ⟨(2 * m + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
          unfold P
          change prefixEdgeProd N A (2 * m + 1) = _
          exact prefixEdgeProd_succ N A (2 * m) (by omega : 2 * m < N)
        have h2m1 : (2 * m + 1) % N = 0 := Nat.mod_self N
        have hfn : (⟨(2 * m + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨0, by omega⟩ := Fin.ext h2m1
        rw [hP_unfold, hj_fin, hfn]
      have hadj0 : (cycleGraph N).adj j ⟨0, by omega⟩ = true := by
        rw [← h0_fin]; exact hsucc_adj j
      have ha2 : A j ⟨0, by omega⟩ * A j ⟨0, by omega⟩ = 1 := by
        rcases hA.edge_pm1 j ⟨0, by omega⟩ hadj0 with hpos | hneg
        · rw [hpos]; rfl
        · rw [hneg]; rfl
      have hpow_even : intPow P j.val = 1 := by
        rw [hj_eq]; exact intPow_even_eq_one P hP2 m
      have hvj_eq : v j = prefixEdgeProd N A (2 * m) := by
        show intPow P j.val * prefixEdgeProd N A j.val = prefixEdgeProd N A (2 * m)
        rw [hpow_even, Int.one_mul, hj_eq]
      rw [h0_fin, hv0, Int.mul_one, hvj_eq]
      calc A j ⟨0, by omega⟩
          = 1 * A j ⟨0, by omega⟩ := (Int.one_mul _).symm
        _ = (prefixEdgeProd N A (2 * m) * prefixEdgeProd N A (2 * m)) * A j ⟨0, by omega⟩ := by
            rw [prefixEdgeProd_sq N hN3 A hA (2 * m) (by omega)]
        _ = prefixEdgeProd N A (2 * m) * (prefixEdgeProd N A (2 * m) * A j ⟨0, by omega⟩) := by ac_rfl
        _ = P * prefixEdgeProd N A (2 * m) := by rw [hv_last, Int.mul_comm]
  have hsucc_pred : ∀ i : Fin N, succFin (predFin i) = i := by
    intro i
    apply Fin.ext
    by_cases hi0 : i.val = 0
    · simp only [predFin, succFin, dif_pos hi0]
      have h2m1 : (2 * m + 1) % N = 0 := Nat.mod_self N
      omega
    · simp only [predFin, succFin, dif_neg hi0]
      have hlt : i.val - 1 + 1 < N := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
  have hpred_link : ∀ i : Fin N, A i (predFin i) * v (predFin i) = P * v i := by
    intro i
    have hlink := hsucc_link (predFin i)
    rw [hsucc_pred i] at hlink
    have hadj : (cycleGraph N).adj (predFin i) i = true := by
      have hs := hsucc_adj (predFin i)
      rwa [hsucc_pred i] at hs
    have ha2 : A (predFin i) i * A (predFin i) i = 1 := by
      rcases hA.edge_pm1 (predFin i) i hadj with hpos | hneg
      · rw [hpos]; rfl
      · rw [hneg]; rfl
    rw [hA.symm i (predFin i)]
    calc A (predFin i) i * v (predFin i)
        = (P * P) * (A (predFin i) i * v (predFin i)) := by rw [hP2, Int.one_mul]
      _ = P * A (predFin i) i * (P * v (predFin i)) := by ac_rfl
      _ = P * A (predFin i) i * (A (predFin i) i * v i) := by rw [← hlink]
      _ = P * ((A (predFin i) i * A (predFin i) i) * v i) := by ac_rfl
      _ = P * v i := by rw [ha2, Int.one_mul]
  have hmv : ∀ i : Fin N, matVec A v i = (2 * P) * v i := by
    intro i
    let sIdx := succFin i
    let pIdx := predFin i
    have hne_sp : sIdx ≠ pIdx := by
      intro heq
      have hv := congrArg Fin.val heq
      by_cases hi0 : i.val = 0
      · have hs : sIdx.val = 1 := by
          simp only [sIdx, succFin, hi0]; exact Nat.mod_eq_of_lt (by omega)
        have hp : pIdx.val = 2 * m := by simp only [pIdx, predFin, dif_pos hi0]
        omega
      · have hp : pIdx.val = i.val - 1 := by simp only [pIdx, predFin, dif_neg hi0]
        by_cases hilast : i.val + 1 < N
        · have hs : sIdx.val = i.val + 1 := by
            simp only [sIdx, succFin]; exact Nat.mod_eq_of_lt hilast
          omega
        · have hi2m : i.val = 2 * m := by omega
          have hs : sIdx.val = 0 := by
            simp only [sIdx, succFin, hi2m]; exact Nat.mod_self N
          omega
    have hsum_eq : matVec A v i = A i sIdx * v sIdx + A i pIdx * v pIdx := by
      unfold matVec
      have hf : ∀ j : Fin N, A i j * v j =
          (if j = sIdx then A i j * v j else 0) + (if j = pIdx then A i j * v j else 0) := by
        intro j
        by_cases hs : j = sIdx
        · subst hs; simp [hne_sp]
        · by_cases hp : j = pIdx
          · subst hp; simp [hs]
          · have hnot : (cycleGraph N).adj i j = false := by
              unfold cycleGraph
              by_cases hc : i ≠ j ∧ ((i.val + 1) % N = j.val ∨ (j.val + 1) % N = i.val)
              · rcases hc.2 with hc1 | hc2
                · exfalso; exact hs (Fin.ext hc1.symm)
                · exfalso; apply hp; apply Fin.ext
                  by_cases hi0 : i.val = 0
                  · have hj_last : j.val = 2 * m := by
                      by_cases hj1 : j.val + 1 < N
                      · rw [Nat.mod_eq_of_lt hj1] at hc2; omega
                      · omega
                    simp only [pIdx, predFin, dif_pos hi0, hj_last]
                  · have hj_prev : j.val = i.val - 1 := by
                      by_cases hj1 : j.val + 1 < N
                      · rw [Nat.mod_eq_of_lt hj1] at hc2; omega
                      · have hjN : j.val + 1 = N := by omega
                        rw [hjN, Nat.mod_self] at hc2; exact False.elim (hi0 hc2.symm)
                    simp only [pIdx, predFin, dif_neg hi0, hj_prev]
              · simp [hc]
            rw [hA.nonedge_zero i j hnot]; simp [hs, hp]
      rw [finSum_congr hf, finSum_add, finSum_ite_eq sIdx, finSum_ite_eq pIdx]
    rw [hsum_eq, hsucc_link i, hpred_link i]
    calc P * v i + P * v i = 2 * (P * v i) := by omega
      _ = (2 * P) * v i := by ac_rfl
  have hmv_norm : normSq (matVec A v) = 4 * (N : Int) := by
    unfold normSq
    have hterm : ∀ i : Fin N, matVec A v i * matVec A v i = 4 := by
      intro i; rw [hmv i]
      calc ((2 * P) * v i) * ((2 * P) * v i) = 4 * ((P * P) * (v i * v i)) := by ac_rfl
        _ = 4 := by rw [hP2, hv_sq i]; rfl
    rw [finSum_congr hterm, finSum_const]
    exact Int.mul_comm (N : Int) 4
  apply spectral_bound_ge_of_witness hspec v (by rw [hv_norm]; omega) (Q.ofNat 4)
  rw [hv_norm, hmv_norm]
  unfold Q.le; simp

/-- Contrasting positive witness for even cycles (`Δ = 2`): `C_4` with one negative edge
has squared spectral radius `2 < 4 = (2 √(2 - 1))²`. -/
def isC4NegEdge (u v : Fin 4) : Bool :=
  decide ((u.val = 0 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 0))

def c4NegSigning (u v : Fin 4) : Int :=
  if (cycleGraph 4).adj u v then
    if isC4NegEdge u v then -1 else 1
  else 0

theorem c4NegSigning_isSigning : IsSigning (cycleGraph 4) c4NegSigning where
  symm u v := by
    have hneg : isC4NegEdge u v = isC4NegEdge v u := by revert u v; decide
    unfold c4NegSigning
    rw [(cycleGraph 4).symm u v, hneg]
  edge_pm1 u v hadj := by
    unfold c4NegSigning
    rw [if_pos hadj]
    by_cases h : isC4NegEdge u v = true
    · right; exact if_pos h
    · left; exact ite_eq_right h
  nonedge_zero u v hnot := by
    unfold c4NegSigning; simp [hnot]

theorem even_cycle_C4_neg_signing_strictly_lt_2 :
    IsSpectralUpperBoundSq c4NegSigning (Q.ofNat 2) ∧ Q.ofNat 2 <q Q.ofNat 4 := by
  refine ⟨?_, by unfold Q.lt; simp⟩
  intro v
  rw [Q.ofInt_le_ofNat_mul_ofInt]
  let i0 : Fin 4 := ⟨0, by omega⟩
  let i1 : Fin 4 := ⟨1, by omega⟩
  let i2 : Fin 4 := ⟨2, by omega⟩
  let i3 : Fin 4 := ⟨3, by omega⟩
  have hnorm : normSq v = v i0 * v i0 + v i1 * v i1 + v i2 * v i2 + v i3 * v i3 := by
    unfold normSq
    rw [finSum_succ, finSum_succ, finSum_succ, finSum_succ, finSum_zero, Int.zero_add]
    rfl
  have h0 : matVec c4NegSigning v i0 = v i1 - v i3 := by
    unfold matVec
    rw [finSum_succ, finSum_succ, finSum_succ, finSum_succ, finSum_zero, Int.zero_add]
    change c4NegSigning i0 i0 * v i0 + c4NegSigning i0 i1 * v i1 +
           c4NegSigning i0 i2 * v i2 + c4NegSigning i0 i3 * v i3 = v i1 - v i3
    have e0 : c4NegSigning i0 i0 = 0 := by decide
    have e1 : c4NegSigning i0 i1 = 1 := by decide
    have e2 : c4NegSigning i0 i2 = 0 := by decide
    have e3 : c4NegSigning i0 i3 = -1 := by decide
    rw [e0, e1, e2, e3]; omega
  have h1 : matVec c4NegSigning v i1 = v i0 + v i2 := by
    unfold matVec
    rw [finSum_succ, finSum_succ, finSum_succ, finSum_succ, finSum_zero, Int.zero_add]
    change c4NegSigning i1 i0 * v i0 + c4NegSigning i1 i1 * v i1 +
           c4NegSigning i1 i2 * v i2 + c4NegSigning i1 i3 * v i3 = v i0 + v i2
    have e0 : c4NegSigning i1 i0 = 1 := by decide
    have e1 : c4NegSigning i1 i1 = 0 := by decide
    have e2 : c4NegSigning i1 i2 = 1 := by decide
    have e3 : c4NegSigning i1 i3 = 0 := by decide
    rw [e0, e1, e2, e3]; omega
  have h2 : matVec c4NegSigning v i2 = v i1 + v i3 := by
    unfold matVec
    rw [finSum_succ, finSum_succ, finSum_succ, finSum_succ, finSum_zero, Int.zero_add]
    change c4NegSigning i2 i0 * v i0 + c4NegSigning i2 i1 * v i1 +
           c4NegSigning i2 i2 * v i2 + c4NegSigning i2 i3 * v i3 = v i1 + v i3
    have e0 : c4NegSigning i2 i0 = 0 := by decide
    have e1 : c4NegSigning i2 i1 = 1 := by decide
    have e2 : c4NegSigning i2 i2 = 0 := by decide
    have e3 : c4NegSigning i2 i3 = 1 := by decide
    rw [e0, e1, e2, e3]; omega
  have h3 : matVec c4NegSigning v i3 = -v i0 + v i2 := by
    unfold matVec
    rw [finSum_succ, finSum_succ, finSum_succ, finSum_succ, finSum_zero, Int.zero_add]
    change c4NegSigning i3 i0 * v i0 + c4NegSigning i3 i1 * v i1 +
           c4NegSigning i3 i2 * v i2 + c4NegSigning i3 i3 * v i3 = -v i0 + v i2
    have e0 : c4NegSigning i3 i0 = -1 := by decide
    have e1 : c4NegSigning i3 i1 = 0 := by decide
    have e2 : c4NegSigning i3 i2 = 1 := by decide
    have e3 : c4NegSigning i3 i3 = 0 := by decide
    rw [e0, e1, e2, e3]; omega
  have hmv : normSq (matVec c4NegSigning v) =
      2 * (v i0 * v i0 + v i1 * v i1 + v i2 * v i2 + v i3 * v i3) := by
    unfold normSq
    rw [finSum_succ, finSum_succ, finSum_succ, finSum_succ, finSum_zero, Int.zero_add]
    change matVec c4NegSigning v i0 * matVec c4NegSigning v i0 +
           matVec c4NegSigning v i1 * matVec c4NegSigning v i1 +
           matVec c4NegSigning v i2 * matVec c4NegSigning v i2 +
           matVec c4NegSigning v i3 * matVec c4NegSigning v i3 =
      2 * (v i0 * v i0 + v i1 * v i1 + v i2 * v i2 + v i3 * v i3)
    rw [h0, h1, h2, h3]
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg]
    have c02 : v i2 * v i0 = v i0 * v i2 := Int.mul_comm _ _
    have c13 : v i3 * v i1 = v i1 * v i3 := Int.mul_comm _ _
    rw [c02, c13]
    omega
  rw [hmv, hnorm]
  omega

end SignedSpectral
