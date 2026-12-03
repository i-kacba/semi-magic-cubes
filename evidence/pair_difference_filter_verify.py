"""Verify positive rank for all 36 pairs of a positive eight-cube grid."""

from fractions import Fraction
from itertools import combinations


ROOTS = (72, 115, 675, 165, 178, 678, 618, 619)
MISSING = 543202659

# D = scale^3 * (a^3 - b^3) / w^3.
CERTIFICATES = {
    538710534: (
        3,
        4457955917056210292754297285552876241015453,
        -373745830981434304411666766665000457771923,
        16439571129208882738807865120751716343218,
    ),
    542829411: (
        3,
        3300696652432122625518994527883,
        3043438831384265687455694312587,
        7284018498972628814496850392,
    ),
    541681784: (2, 364220035814, 246529995351, 789596831),
    537562907: (
        1,
        66288370648082408709310651956814460466479575795696043907363808303673242032661730646076425593500843470733110830667935508015634899592717770774744700574157163059639748264128285535337460543449264191458181865509147897460,
        50647999963938398631847989047919609608376916334598527500584772120869089886055597582748172560368685811220859671935978485379955437322348735460631369999333135693594325767703720907183080540304679216161796733346996979347,
        66955578064644847873712444655494832951724507764102854788708014636204279991308726852660894309526895329728037666754955131861782984734243723738523066986634789646330017742400939433580963346085528170402178204180025871,
    ),
}


def verify_point(difference, scale, a, b, w):
    assert scale > 0 and w > 0 and a > b
    assert scale**3 * (a**3 - b**3) == difference * w**3
    x = Fraction(12 * difference * w, scale * (a - b))
    y = Fraction(36 * difference * (a + b), a - b)
    assert y**2 == x**3 - 432 * difference**2
    # The only possible affine rational torsion has y in this set.
    assert y not in (0, 36 * difference, -36 * difference)


def main():
    assert all(root > 0 for root in ROOTS)
    assert 815**3 < MISSING < 816**3
    values = tuple(root**3 for root in ROOTS) + (MISSING,)
    assert len(set(values)) == 9
    for row in (1, 2):
        for column in (1, 2):
            assert values[3 * row + column] == values[3 * row] + values[column] - values[0]

    known = {
        high**3 - low**3: (1, high, low, 1)
        for low, high in combinations(sorted(ROOTS), 2)
    }
    pairs = [high - low for low, high in combinations(sorted(values), 2)]
    assert set(pairs) - known.keys() == CERTIFICATES.keys()
    for difference, certificate in (known | CERTIFICATES).items():
        verify_point(difference, *certificate)
    print(f"{len(pairs)} nonzero pairwise differences in {len(set(pairs))} distinct values have positive rank.")


if __name__ == "__main__":
    main()
