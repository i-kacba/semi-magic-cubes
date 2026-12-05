#!/bin/sh
# Extract the exact Debian build used in the report without a system install.
set -eu
cd -- "$(dirname -- "$0")"
mkdir -p packages local-singular
while IFS= read -r path; do
    package="packages/${path##*/}"
    if [ ! -f "$package" ]; then
        curl -fsSL "https://deb.debian.org/debian/pool/main/$path" -o "$package"
    fi
    bsdtar -xOf "$package" data.tar.xz | bsdtar -xf - -C local-singular
done <<'PACKAGES'
s/singular/singular-ui_4.4.1.5+ds-2+b3_amd64.deb
s/singular/libsingular4m4n1_4.4.1.5+ds-2+b3_amd64.deb
s/singular/singular-data_4.4.1.5+ds-2_all.deb
s/singular/singular-modules_4.4.1.5+ds-2+b3_amd64.deb
f/flint/libflint24_3.6.0-3_amd64.deb
n/ntl/libntl45_11.6.0-3_amd64.deb
g/gmp/libgmp10_6.3.0+dfsg-5+b2_amd64.deb
g/gf2x/libgf2x3_1.3.0-3+b2_amd64.deb
c/cddlib/libcdd0t64_094n-1_amd64.deb
PACKAGES
