"""Checked symbolic instructions for the even pair in an odd-degree tail.

A row's shape ab reserves a odd and b even stars.  In a rule >q/U/V/W/Z,
the first row supplies q,V,Z and the second supplies U,W.  '<' reverses
their roles.  0 is a neutral remainder, never a star.  The columns are
(N,O), (N,E), (D,O), (D,E).  A dash makes no claim for that entrance.
"""

from __future__ import annotations

from typing import NamedTuple


class Rule(NamedTuple):
    swap: bool
    q: str
    u: str
    v: str
    w: str
    z: str

    def word(self, pivot: str) -> str:
        return self.q + pivot + self.u + self.v + self.w + self.z


_TEXT = """
13 20 >1/011///0222 >2/011///0221 >1/011///0222 >2/011///0122
13 02 >1/022///0222 >1/202///2022 >1/022///0222 >2/022///0221
13 04 >1/02222///0222 >1/20222///2022 >1/02222///0222 >2/02222///0122
13 11 >1/012///2022 <1/20221///02 >1/0/022/12/2 >2/012///2021
13 13 >1/01222///2022 >1/20221///0222 >1/02212///2022 >2/01222///2012
31 20 >1/011///0112 <1/20111///10 >1/0/012/11/1 >2/011///0111
31 02 >1/0/011/22/2 >1/202///2011 >1/022///0112 <2/01112///20
31 04 >1/02222///0112 >1/20222///2011 >1/022/011/22/2 >2/02222///0111
31 11 >1/012///2011 >1/201///1021 >1/012///1120 <1/11201///02
31 13 >1/02212///1120 >1/20221///0112 >1/02212///2011 <1/11201///0222
22 20 >1/011///0122 >2/0/012/11/1 >1/011///0221 >2/011///0112
22 02 >1/022///0221 >1/202///2012 >1/022///0122 >2/0/011/22/2
22 04 >1/02222///0122 >1/20222///2021 >1/02222///0221 >2/02222///0112
22 11 >1/012///2021 >1/201///1022 <1/01122///02 >2/012///2011
22 13 >1/01222///2012 >1/20221///0122 >1/02212///2021 >2/02212///1120
24 20 >1/011///012222 >2/011///011222 >1/011///022122 >2/011///011222
24 02 >1/022///022122 >1/202///201222 >1/022///012222 >2/022///011222
24 04 >1/02222///012222 >1/20222///202212 >1/02222///022122 >2/02222///011222
24 11 >1/012///202212 >1/201///102222 <1/01122/0/22/2 >2/012///201122
24 13 >1/01222///201222 >1/20221///012222 >1/02212///202212 >2/02212///112022
15 20 >1/011///022222 >2/011///022122 >1/011///022222 >2/011///012222
15 02 >1/022///022222 >1/202///202222 >1/022///022222 >2/022///022122
15 04 >1/02222///022222 >1/20222///202222 >1/02222///022222 >2/02222///012222
15 11 >1/012///202222 <1/20221/0/22/2 <1/0221222///20 >2/012///202212
15 13 >1/01222///202222 >1/20221///022222 >1/02212///202222 >2/01222///201222
02 11 <1/0/0/22/2 <1/202///20 <1/022///02 >2/012///20
04 11 <1/02222///02 >2/0/022/12/2 <1/022/0/22/2 >2/012///2022
20 20 >1/011///01 - - -
20 02 - - >1/022///01 <2/011///02
20 04 >1/02222///01 <2/011///0222 - <2/011///0222
20 11 <1/011///02 >1/201///10 - <2/011///01
02 02 - >2/022///02 - >2/0/0/22/2
02 04 - >2/022/0/22/2 - >2/02222///02
04 04 - >2/02222///0222 - >2/02222///0222
11 11 >1/012///20 - - -
"""


def _read(text: str) -> Rule | None:
    if text == "-":
        return None
    if text[0] not in "<>":
        raise ValueError(text)
    return Rule(text[0] == "<", *text[1:].split("/"))


RULES = {}
for _line in _TEXT.strip().splitlines():
    _a, _b, *_row = _line.split()
    if (_a, _b) in RULES or len(_row) != 4:
        raise ValueError(_line)
    RULES[_a, _b] = tuple(map(_read, _row))


def parse(d: bool, word: str) -> list[str]:
    """A forward, deterministic derivation in the checked payment grammar."""
    steps = []
    while word:
        if word.startswith("0"):
            name, size = "pad", 1
        elif not d and word.startswith("1"):
            name, size = "o", 1
        elif not d and word.startswith("21112"):
            name, size = "eoooe", 5
        elif not d and word in ("2", "222"):
            return steps + ["e" * len(word)]
        elif d and word == "21":
            return steps + ["eo"]
        elif d and word == "12111":
            return steps + ["oeooo"]
        elif d and word.startswith("12112"):
            name, size, d = "oeooe", 5, False
        elif d and word.startswith("11"):
            name, size = "oo", 2
        elif word.startswith("22"):
            name, size, d = "ee", 2, not d
        else:
            raise ValueError((d, word))
        steps.append(name)
        word = word[size:]
    return steps + ["nil"]


class Switch(NamedTuple):
    order: tuple[int, ...]
    path: str
    tips: str
    parts: tuple[str, ...]

    def word(self) -> str:
        if self.path == "C":
            a, aa, b, bb, c, cc, d, dd = self.tips
            u, v, w, z = self.parts
            return u + b + a + v + w + d + bb + c + aa + dd + cc + z
        a, aa, c, cc, d, dd = self.tips
        u, left, w, right, z = self.parts
        return u + d + a + c + aa + left + w + right + dd + cc + z


# The order digits permute X,Y,Z,Z. Path C is a cycle and T a triangle.
_SWITCHES = """
20021111 0 0 1230 C22212111/0/0/0/0
20021111 0 1 0231 T111222/0/201/0//0
20021111 1 0 2130 C21221211/0/0/0/0
20021111 1 1 1230 C22212111/0/0/0/0
20021113 0 0 2130 C21221211/0/0/022/0
20021113 0 1 1230 C22212111/0/0/022/0
20021113 1 0 1230 C22212111/0/0/022/0
20021113 1 1 2031 T212222/0/11/201/0/0
20021313 0 0 1230 C22212111/0/022/022/0
20021313 0 1 0231 T111222/0//202/20221/0
20021313 1 0 2130 C21221211/022/0/022/0
20021313 1 1 1230 C22212111/0/022/022/0
20041111 0 0 2130 C21221211/0/022/0/0
20041111 0 1 1230 C22212111/022/0/0/0
20041111 1 0 1230 C22212111/022/0/0/0
20041111 1 1 2301 C21211122/0/0/0/022
20041113 0 0 1230 C22212111/022/0/022/0
20041113 0 1 2301 C21211122/0/022/0/022
20041113 1 0 2130 C21221211/0/022/022/0
20041113 1 1 1230 C22212111/022/0/022/0
20041313 0 0 2130 C21221211/022/022/022/0
20041313 0 1 1230 C22212111/022/022/022/0
20041313 1 0 1230 C22212111/022/022/022/0
20041313 1 1 2301 C21211122/022/022/0/022
"""
SWITCHES = {}
for _line in _SWITCHES.strip().splitlines():
    _names, _i, _j, _order, _rule = _line.split()
    _tips, *_parts = _rule.split("/")
    _key = (_names, int(_i), int(_j))
    if _key in SWITCHES or _tips[0] not in "CT":
        raise ValueError(_line)
    SWITCHES[_key] = Switch(tuple(map(int, _order)), _tips[0], _tips[1:], tuple(_parts))

