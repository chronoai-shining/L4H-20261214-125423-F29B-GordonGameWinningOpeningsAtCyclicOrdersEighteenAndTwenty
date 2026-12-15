import GordonScanTrace

namespace GordonCertificate

def checkPacked (order : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool → ℕ → Option ℕ :=
  checkScan order

theorem checkPacked_sound (order fuel current visited used : ℕ) (wanted : Bool)
    (code rest : ℕ)
    (h : checkPacked order fuel current visited used wanted code = some rest) :
    Checked order fuel current visited used wanted :=
  checkScan_sound order fuel current visited used wanted code rest h

end GordonCertificate
